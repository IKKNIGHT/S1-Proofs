#!/usr/bin/env python3
"""Counterexample-to-Lean converter.

Give it a conjecture spec (TOML) naming a concrete graph (graph6) and a
Graffiti-style conjecture. It

1. computes every invariant in the conjecture on the graph,
2. checks that the graph really is a counterexample (hypotheses hold, the
   conclusion fails), and stops with a clear message if not,
3. emits a self-contained Lean file: the graph, a `DistCert` distance matrix,
   the conjecture as a `Prop`, one lemma per invariant value (only in the
   direction the refutation needs), and `theorem not_conjecture : ¬ Conjecture`.

All finite checks go through kernel `decide`; the generic glue lives in
`S1Proofs/Common/Refute.lean`.

Spec format (see `scripts/specs/*.toml`):

    name       = "WOWII358"                 # used for the namespace / file name
    title      = "Written on the Wall II, Conjecture 358"
    graph6     = "RhCGGCGOC??@?@??_?G?@??C?@??O?"
    graph_name = "Q3"                       # optional, default "G"
    class      = ["tree", "n > 2"]          # tree | connected | n > k | n >= k
    premises   = ["maxDistEven = gamma"]    # optional list of relations
    conclusion = "eccC/2 + isolates(S) <= gammaT"   # a relation or a property name
    description = "..."                     # optional docstring text

    [witnesses]                             # optional: fix witness sets
    gammaT = [0, 1, 4, 5, 6, 10, 13, 14, 15]

Relations are linear: invariants and numbers combined with + - and
multiplication / division by numbers, compared with <= >= < > =.

Run `python3 scripts/cex2lean.py --list` for the supported invariants.
"""
from __future__ import annotations

import argparse
import ast
import itertools
import re
import sys
import tomllib
from dataclasses import dataclass, field
from fractions import Fraction

import networkx as nx


# --------------------------------------------------------------------------
# Graph context: the concrete graph plus everything we have emitted for it
# --------------------------------------------------------------------------

@dataclass
class Ctx:
    G: nx.Graph
    g6: str
    gname: str
    witnesses: dict
    lemmas: list = field(default_factory=list)   # emitted Lean text blocks, in order
    done: set = field(default_factory=set)        # names of emitted blocks

    @property
    def n(self) -> int:
        return self.G.number_of_nodes()

    def emit(self, key: str, text: str) -> None:
        if key not in self.done:
            self.done.add(key)
            self.lemmas.append(text)

    def fin(self) -> str:
        return f"Fin {self.n}"

    def fs(self, xs) -> str:
        """A `Finset (Fin n)` literal."""
        xs = sorted(xs)
        return "(∅ : Finset (Fin %d))" % self.n if not xs else \
            "({%s} : Finset (Fin %d))" % (", ".join(map(str, xs)), self.n)

    # ---- distance matrix -------------------------------------------------
    def dist(self):
        if not hasattr(self, "_dist"):
            if not nx.is_connected(self.G):
                sys.exit("error: distance-based invariants need a connected graph")
            self._dist = dict(nx.all_pairs_shortest_path_length(self.G))
        return self._dist

    def need_dist(self) -> str:
        g, n = self.gname, self.n
        D = self.dist()
        rows = ",\n    ".join("![" + ", ".join(str(D[s][t]) for t in range(n)) + "]"
                              for s in range(n))
        self.emit("dist", f"""/-- BFS distance matrix of `{g}`. -/
def {g}Dist : Fin {n} → Fin {n} → ℕ := ![
    {rows}]

lemma {g}_distCert : DistCert {g} {g}Dist where
  zero := by decide
  lip := by decide
  desc := by decide""")
        return f"{g}_distCert"

    def ecc(self):
        D = self.dist()
        return {v: max(D[v].values()) for v in self.G}

    def need_radius(self) -> str:
        cert = self.need_dist()
        g = self.gname
        ecc = self.ecc()
        r = min(ecc.values())
        v0 = min(v for v in ecc if ecc[v] == r)
        self.emit("radius", f"""lemma {g}_radius : {g}.radius = (({r} : ℕ) : ℕ∞) :=
  {cert}.radius_eq {v0} (by decide) (by decide)""")
        return f"{g}_radius"

    def need_center(self) -> str:
        cert = self.need_dist()
        rad = self.need_radius()
        g = self.gname
        ecc = self.ecc()
        r = min(ecc.values())
        C = [v for v in ecc if ecc[v] == r]
        self.emit("center", f"""lemma {g}_center : {g}.center = ↑{self.fs(C)} := by
  rw [{cert}.center_eq {rad}]
  exact congrArg _ (by decide)""")
        return f"{g}_center"


# --------------------------------------------------------------------------
# Invariants
# --------------------------------------------------------------------------

def edges(G):
    return sorted((min(u, v), max(u, v)) for u, v in G.edges())


def leaves(G):
    return {v for v in G if G.degree(v) == 1}


def support(G):
    return {v for v in G if any(G.degree(w) == 1 for w in G[v])}


def vertex_set(G, spec: str):
    """`S`, `L`, `S+L` (or `S∪L`)."""
    out = set()
    for part in re.split(r"[+∪]", spec.replace(" ", "")):
        if part == "S":
            out |= support(G)
        elif part == "L":
            out |= leaves(G)
        else:
            sys.exit(f"error: unknown vertex set `{part}` (use S, L, S+L)")
    return out


def vertex_set_lean(spec: str, g: str) -> str:
    parts = [p for p in re.split(r"[+∪]", spec.replace(" ", ""))]
    names = {"S": f"supportVertices {g}", "L": f"leaves {g}"}
    return " ∪ ".join(f"({names[p]})" if len(parts) > 1 else names[p] for p in parts)


def is_dominating(G, D):
    return all(v in D or any(w in D for w in G[v]) for v in G)


def is_total_dominating(G, D):
    return all(any(w in D for w in G[v]) for v in G)


def min_set(G, pred, name, ctx):
    memo = ctx.__dict__.setdefault("_minset", {})
    if name not in memo:
        memo[name] = _min_set(G, pred, name, ctx)
    return memo[name]


def _min_set(G, pred, name, ctx):
    if name in ctx.witnesses:
        D = set(ctx.witnesses[name])
        if not pred(G, D):
            sys.exit(f"error: witness for {name} does not have the property")
        # still compute the true minimum to decide which bounds are provable
    for k in range(0, G.number_of_nodes() + 1):
        for D in itertools.combinations(sorted(G), k):
            if pred(G, set(D)):
                return k, set(D)
    return None, None


@dataclass
class Inv:
    """A numeric invariant. `value(ctx)`; `term(g)` is its Lean ℕ-valued term;
    `prove(ctx, need)` emits lemmas and returns a list of (lemma, kind, value)
    with kind in {"eq", "le", "ge"} meaning `term = v`, `term ≤ v`, `v ≤ term`."""
    doc: str
    value: callable
    term: callable
    prove: callable


def decide_eq(key):
    """An invariant whose value Lean can compute directly with `decide`."""
    def prove(ctx, need, arg):
        v = INV[key].value(ctx, arg)
        nm = f"{ctx.gname}_{lean_ident(key, arg)}"
        ctx.emit(nm, f"lemma {nm} : {INV[key].term(ctx.gname, arg)} = {v} := by decide")
        return [(nm, "eq", v)]
    return prove


def lean_ident(key, arg):
    return key if arg is None else key + "_" + re.sub(r"\W", "", arg)


def prove_order(ctx, need, arg):
    return [("rfl", "eq", ctx.n)]


def prove_size(ctx, need, arg):
    g, m = ctx.gname, ctx.G.number_of_edges()
    nm = f"{g}_size"
    ctx.emit(nm, f"lemma {nm} : {g}.edgeFinset.card = {m} :=\n"
                 f"  edgeFinset_card_of_degree_sum (by decide)")
    return [(nm, "eq", m)]


def prove_radius(ctx, need, arg):
    nm = ctx.need_radius()
    r = min(ctx.ecc().values())
    ctx.emit(nm + "_toNat", f"lemma {nm}_toNat : {ctx.gname}.radius.toNat = {r} := by\n"
                            f"  rw [{nm}]; exact ENat.toNat_natCast _")
    return [(nm + "_toNat", "eq", r)]


def prove_diam(ctx, need, arg):
    cert = ctx.need_dist()
    d = max(ctx.ecc().values())
    nm = f"{ctx.gname}_diam"
    ctx.emit(nm, f"lemma {nm} : {ctx.gname}.diam = {d} :=\n"
                 f"  {cert}.diam_eq (by decide) (by decide)")
    return [(nm, "eq", d)]


def ecc_center_value(ctx):
    D = ctx.dist()
    ecc = ctx.ecc()
    r = min(ecc.values())
    C = [v for v in ecc if ecc[v] == r]
    return max(min(D[v][c] for c in C) for v in ctx.G)


def prove_eccC(ctx, need, arg):
    cert = ctx.need_dist()
    cen = ctx.need_center()
    g = ctx.gname
    e = ecc_center_value(ctx)
    nm = f"{g}_eccC"
    ctx.emit(nm, f"lemma {nm} : (eccSet {g} {g}.center).toNat = {e} := by\n"
                 f"  rw [{cen}, {cert}.eccSet_eq _ {e} (by decide) (by decide)]; exact ENat.toNat_natCast _")
    return [(nm, "eq", e)]


def dist_even_values(ctx):
    D = ctx.dist()
    return {v: sum(1 for w in ctx.G if D[v][w] % 2 == 0) for v in ctx.G}


def prove_maxDistEven(ctx, need, arg):
    cert = ctx.need_dist()
    v = max(dist_even_values(ctx).values())
    nm = f"{ctx.gname}_maxDistEven"
    ctx.emit(nm, f"lemma {nm} : univ.sup (distEven {ctx.gname}) = {v} := by\n"
                 f"  rw [{cert}.distEven_funext]; decide")
    return [(nm, "eq", v)]


def min_set_prover(key, pred, lean_pred, mono):
    def prove(ctx, need, arg):
        g = ctx.gname
        k, Dmin = min_set(ctx.G, pred, key, ctx)
        if k is None:
            sys.exit(f"error: no set has the property for {key}")
        out = []
        term = INV[key].term(g, arg)
        if need & {"le", "eq"} or not need:
            W = set(ctx.witnesses.get(key, Dmin))
            nm = f"{g}_{key}_le"
            ctx.emit(nm, f"""lemma {nm} : {term} ≤ {len(W)} :=
  sInf_card_le (P := {lean_pred} {g}) {ctx.fs(W)} (by decide)""")
            out.append((nm, "le", len(W)))
        if need & {"ge", "eq"}:
            if k == 0:
                out.append(("Nat.zero_le _", "ge", 0))
            else:
                nm = f"{g}_{key}_ge"
                ctx.emit(nm, f"""lemma {nm} : {k} ≤ {term} :=
  lt_sInf_card (fun _ _ h => {mono} {g} h) {k - 1} (by decide)
    ⟨{ctx.fs(Dmin)}, by decide⟩ (by decide +kernel)""")
                out.append((nm, "ge", k))
        return out
    return prove


def prove_isolates(ctx, need, arg):
    return decide_eq("isolates")(ctx, need, arg)


def prove_comp(ctx, need, arg):
    if "le" in need or "eq" in need:
        sys.exit("error: comp(X) only supports lower bounds (it must appear on the side "
                 "that the counterexample makes large)")
    g = ctx.gname
    X = vertex_set(ctx.G, arg)
    H = ctx.G.subgraph(X)
    comps = [sorted(c) for c in nx.connected_components(H)]
    reps = [c[0] for c in comps]
    label = {v: c[0] for c in comps for v in c}
    cases = " ".join(f"| {v} => {label[v]}" for v in sorted(label) if label[v] != v)
    nm = f"{g}_comp{lean_ident('', arg)}"
    lab = nm + "_label"
    ctx.emit(nm, f"""/-- Component labels for `⟨{arg}⟩` (each vertex ↦ least vertex of its component). -/
def {lab} : Fin {ctx.n} → Fin {ctx.n}
  {cases + ' ' if cases else ''}| v => v

lemma {nm} : {len(reps)} ≤ {INV['comp'].term(g, arg)} := by
  refine le_numComponents {g} {lab} ?_ ![{", ".join(map(str, reps))}] ?_ ?_
  · intro v w hv hw hadj
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hv hw
    revert v w
    decide
  · intro i; fin_cases i <;> decide
  · decide""")
    return [(nm, "ge", len(reps))]


INV: dict[str, Inv] = {
    "n": Inv("number of vertices",
             lambda c, a: c.n, lambda g, a: "n", prove_order),
    "m": Inv("number of edges",
             lambda c, a: c.G.number_of_edges(), lambda g, a: f"{g}.edgeFinset.card", prove_size),
    "radius": Inv("radius",
                  lambda c, a: min(c.ecc().values()), lambda g, a: f"{g}.radius.toNat", prove_radius),
    "diam": Inv("diameter",
                lambda c, a: max(c.ecc().values()), lambda g, a: f"{g}.diam", prove_diam),
    "eccC": Inv("eccentricity of the center (largest distance from a vertex to the center)",
                lambda c, a: ecc_center_value(c),
                lambda g, a: f"(eccSet {g} {g}.center).toNat", prove_eccC),
    "maxDistEven": Inv("max over v of #vertices at even distance from v",
                       lambda c, a: max(dist_even_values(c).values()),
                       lambda g, a: f"univ.sup (distEven {g})", prove_maxDistEven),
    "leaves": Inv("number of leaves",
                  lambda c, a: len(leaves(c.G)), lambda g, a: f"(leaves {g}).card", None),
    "support": Inv("number of support vertices",
                   lambda c, a: len(support(c.G)), lambda g, a: f"(supportVertices {g}).card", None),
    "isolates": Inv("isolates(X): isolated vertices of ⟨X⟩, X in S, L, S+L",
                    lambda c, a: sum(1 for v in vertex_set(c.G, a)
                                     if not any(w in vertex_set(c.G, a) for w in c.G[v])),
                    lambda g, a: f"isolatesIn {g} ({vertex_set_lean(a, g)})", prove_isolates),
    "comp": Inv("comp(X): components of ⟨X⟩, X in S, L, S+L (lower bounds only)",
                lambda c, a: nx.number_connected_components(c.G.subgraph(vertex_set(c.G, a))),
                lambda g, a: f"numComponents {g} ↑({vertex_set_lean(a, g)})", prove_comp),
    "gamma": Inv("domination number",
                 lambda c, a: min_set(c.G, is_dominating, "gamma", c)[0],
                 lambda g, a: f"dominationNumber {g}",
                 min_set_prover("gamma", is_dominating, "IsDominating", "isDominating_mono")),
    "gammaT": Inv("total domination number",
                  lambda c, a: min_set(c.G, is_total_dominating, "gammaT", c)[0],
                  lambda g, a: f"totalDominationNumber {g}",
                  min_set_prover("gammaT", is_total_dominating, "IsTotalDominating",
                                 "isTotalDominating_mono")),
}
for _k in ("leaves", "support"):
    INV[_k].prove = decide_eq(_k)


# --------------------------------------------------------------------------
# Properties (non-numeric conclusions) and their refutations
# --------------------------------------------------------------------------

def is_min_tds(G, D):
    return is_total_dominating(G, D) and all(not is_total_dominating(G, D - {v}) for v in D)


def refute_wtd(ctx):
    sizes = {}
    for k in range(1, ctx.n + 1):
        for D in itertools.combinations(sorted(ctx.G), k):
            if is_min_tds(ctx.G, set(D)) and k not in sizes:
                sizes[k] = set(D)
                break
        if len(sizes) == 2:
            break
    if len(sizes) < 2:
        return None
    (a, A), (b, B) = sorted(sizes.items())[:2]
    g = ctx.gname
    nm = f"{g}_not_wtd"
    ctx.emit(nm, f"""/-- Minimal total dominating sets of sizes {a} and {b}. -/
lemma {nm} : ¬ WellTotallyDominated {g} := fun h =>
  absurd (h {ctx.fs(A)} {ctx.fs(B)} (by decide) (by decide)) (by decide)""")
    return nm


PROPS = {
    "wellTotallyDominated": ("all minimal total dominating sets have the same size",
                             "WellTotallyDominated", refute_wtd),
}


# --------------------------------------------------------------------------
# Linear relations
# --------------------------------------------------------------------------

ATOM = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)(\(([^()]*)\))?")
REL = re.compile(r"(<=|>=|≤|≥|<|>|=)")


@dataclass
class Rel:
    src: str
    lhs: ast.expr
    op: str
    rhs: ast.expr
    atoms: dict  # placeholder -> (key, arg)


def parse_rel(src: str) -> Rel:
    parts = REL.split(src)
    if len(parts) != 3:
        sys.exit(f"error: `{src}` must be one comparison `A op B`")
    atoms = {}

    def sub(m):
        key, arg = m.group(1), m.group(3)
        if key not in INV:
            sys.exit(f"error: unknown invariant `{key}` (see --list)")
        ph = f"_a{len(atoms)}"
        atoms[ph] = (key, arg)
        return ph

    lhs = ast.parse(ATOM.sub(sub, parts[0]).strip(), mode="eval").body
    rhs = ast.parse(ATOM.sub(sub, parts[2]).strip(), mode="eval").body
    op = {"≤": "<=", "≥": ">="}.get(parts[1], parts[1])
    return Rel(src, lhs, op, rhs, atoms)


def linear(e: ast.expr) -> dict:
    """Linear form {placeholder or 1: Fraction}."""
    if isinstance(e, ast.Constant):
        return {1: Fraction(str(e.value))}
    if isinstance(e, ast.Name):
        return {e.id: Fraction(1)}
    if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
        return {k: -v for k, v in linear(e.operand).items()}
    if isinstance(e, ast.BinOp):
        a, b = linear(e.left), linear(e.right)
        if isinstance(e.op, (ast.Add, ast.Sub)):
            s = 1 if isinstance(e.op, ast.Add) else -1
            out = dict(a)
            for k, v in b.items():
                out[k] = out.get(k, 0) + s * v
            return out
        if isinstance(e.op, ast.Mult):
            if set(a) == {1}:
                return {k: a[1] * v for k, v in b.items()}
            if set(b) == {1}:
                return {k: b[1] * v for k, v in a.items()}
        if isinstance(e.op, ast.Div) and set(b) == {1}:
            return {k: v / b[1] for k, v in a.items()}
    sys.exit(f"error: only linear expressions are supported, got `{ast.unparse(e)}`")


def to_lean(e: ast.expr, rel: Rel, g: str) -> str:
    if isinstance(e, ast.Constant):
        return f"({e.value} : ℝ)" if isinstance(e.value, int) else f"({Fraction(str(e.value))} : ℝ)"
    if isinstance(e, ast.Name):
        key, arg = rel.atoms[e.id]
        return f"(({INV[key].term(g, arg)} : ℕ) : ℝ)"
    if isinstance(e, ast.UnaryOp):
        return f"-{to_lean(e.operand, rel, g)}"
    op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}[type(e.op)]
    return f"({to_lean(e.left, rel, g)} {op} {to_lean(e.right, rel, g)})"


LEAN_OP = {"<=": "≤", ">=": "≥", "<": "<", ">": ">", "=": "="}


def rel_lean(rel: Rel, g: str) -> str:
    s = f"{to_lean(rel.lhs, rel, g)} {LEAN_OP[rel.op]} {to_lean(rel.rhs, rel, g)}"
    # drop the outermost parentheses on each side for readability
    return s


def evaluate(rel: Rel, ctx: Ctx, override=None):
    vals = {ph: Fraction(INV[k].value(ctx, a)) for ph, (k, a) in rel.atoms.items()}
    vals.update(override or {})
    F = {}
    for side, s in ((rel.rhs, 1), (rel.lhs, -1)):
        for k, v in linear(side).items():
            F[k] = F.get(k, 0) + s * v
    f = sum(v * (vals[k] if k != 1 else 1) for k, v in F.items())  # rhs - lhs
    holds = {"<=": f >= 0, ">=": f <= 0, "<": f > 0, ">": f < 0, "=": f == 0}[rel.op]
    return holds, F, f


def needs(rel: Rel, F: dict, f: Fraction, prove_true: bool) -> dict:
    """Which bound direction each atom needs. F = rhs - lhs."""
    # Target sign of F to establish: +1 means show F >= 0 / F > 0, -1 means F <= 0 / F < 0.
    if rel.op == "=":
        if prove_true:
            return {ph: {"eq"} for ph in rel.atoms}
        target = 1 if f > 0 else -1
    else:
        pos = rel.op in ("<=", "<")   # relation says F >= 0 (or > 0)
        target = (1 if pos else -1) * (1 if prove_true else -1)
    out = {}
    for ph in rel.atoms:
        c = F.get(ph, 0)
        if c == 0:
            out[ph] = set()
        elif (c > 0) == (target > 0):
            out[ph] = {"ge"}   # need lower bounds on atoms that push F the right way
        else:
            out[ph] = {"le"}
    return out


# --------------------------------------------------------------------------
# File generation
# --------------------------------------------------------------------------

def graph_block(ctx: Ctx) -> str:
    g, n = ctx.gname, ctx.n
    E = ", ".join(f"({u}, {v})" for u, v in edges(ctx.G))
    return f"""/-- Edge list of `{g}` (graph6 `{ctx.g6}`). -/
def {g}Edges : List (ℕ × ℕ) := [{E}]

/-- The counterexample `{g}` on `Fin {n}`. -/
def {g} : SimpleGraph (Fin {n}) where
  Adj i j := (i.val, j.val) ∈ {g}Edges ∨ (j.val, i.val) ∈ {g}Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel {g}.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val, j.val) ∈ {g}Edges ∨ (j.val, i.val) ∈ {g}Edges))"""


def class_hyp(c: str, ctx: Ctx):
    """Returns (Lean binder text with graph var `G`, proof term for ctx graph)."""
    c = c.strip()
    if c == "tree":
        if not nx.is_tree(ctx.G):
            sys.exit("error: the graph is not a tree")
        cert = ctx.need_dist()
        nm = f"{ctx.gname}_isTree"
        ctx.emit(nm, f"lemma {nm} : {ctx.gname}.IsTree :=\n"
                     f"  isTree_of_distCert {cert} (by decide)")
        return "G.IsTree", nm
    if c == "connected":
        if not nx.is_connected(ctx.G):
            sys.exit("error: the graph is not connected")
        return "G.Connected", f"{ctx.need_dist()}.connected"
    m = re.fullmatch(r"n\s*(>|>=|≥)\s*(\d+)", c)
    if m:
        k = int(m.group(2))
        ok = ctx.n > k if m.group(1) == ">" else ctx.n >= k
        if not ok:
            sys.exit(f"error: class condition `{c}` fails (n = {ctx.n})")
        return (f"{k} < n" if m.group(1) == ">" else f"{k} ≤ n"), "(by norm_num)"
    sys.exit(f"error: unknown class condition `{c}` (tree, connected, n > k, n >= k)")


def generate(spec: dict) -> str:
    g6 = spec["graph6"]
    G = nx.from_graph6_bytes(g6.encode())
    ctx = Ctx(G, g6, spec.get("graph_name", "G"), spec.get("witnesses", {}))
    if ctx.gname == "G":
        ctx.gname = "Gc"   # avoid clashing with the bound variable `G`
    name = spec["name"]
    premises = [parse_rel(p) for p in spec.get("premises", [])]
    concl_src = spec["conclusion"].strip()
    concl_prop = PROPS.get(concl_src)
    concl = None if concl_prop else parse_rel(concl_src)

    hyps = [class_hyp(c, ctx) for c in spec.get("class", [])]

    report = []
    bounds = []          # (lemma, kind, value, lean term)
    seen_bounds = set()

    def add_bounds(rel, need_map):
        for ph, need in need_map.items():
            if not need:
                continue
            key, arg = rel.atoms[ph]
            for lem, kind, val in INV[key].prove(ctx, need, arg):
                if (lem, kind) not in seen_bounds:
                    seen_bounds.add((lem, kind))
                    bounds.append((lem, kind, val, INV[key].term(ctx.gname, arg)))

    for p in premises:
        holds, F, f = evaluate(p, ctx)
        if not holds:
            sys.exit(f"error: premise `{p.src}` is false on this graph, so it is not a counterexample")
        report.append(f"premise `{p.src}` holds")
        add_bounds(p, needs(p, F, f, True))

    if concl is not None:
        holds, F, f = evaluate(concl, ctx)
        vals = {(k if a is None else f"{k}({a})"): INV[k].value(ctx, a)
                for k, a in concl.atoms.values()}
        if holds:
            sys.exit(f"error: conclusion `{concl.src}` holds on this graph ({vals}); not a counterexample")
        report.append(f"conclusion `{concl.src}` fails: {vals}")
        add_bounds(concl, needs(concl, F, f, False))
        check_bounds_suffice(concl, bounds, ctx)
    else:
        nm = concl_prop[2](ctx)
        if nm is None:
            sys.exit(f"error: could not refute property `{concl_src}` on this graph")
        report.append(f"property `{concl_src}` fails")

    # ---- the conjecture statement ----
    binders = " → ".join([h for h, _ in hyps] +
                         [rel_lean(p, "G") for p in premises] +
                         [f"{concl_prop[1]} G" if concl_prop else rel_lean(concl, "G")])
    conj = f"""/-- **{spec.get('title', name)}**, as stated. -/
def Conjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    {binders}"""

    # ---- the refutation ----
    g = ctx.gname
    lines = ["theorem not_conjecture : ¬ Conjecture := by", "  intro h"]
    for i, (lem, kind, val, term) in enumerate(bounds):
        t = f"(({term} : ℕ) : ℝ)"
        rel = {"eq": "=", "le": "≤", "ge": "≥"}[kind]
        if lem == "rfl":   # the order `n`, which becomes a numeral
            lines.append(f"  have _b_n : (({ctx.n} : ℕ) : ℝ) = {ctx.n} := by norm_num")
            continue
        lines.append(f"  have _b{i} : {t} {rel} {val} := by exact_mod_cast {lem}")
    args = [p for _, p in hyps] + ["(by linarith)" for _ in premises]
    lines.append(f"  have hc := h {ctx.n} {g} {' '.join(args)}")
    if concl_prop:
        lines.append(f"  exact {nm} hc")
    else:
        lines.append("  linarith")
    theorem = "\n".join(lines)

    hdr_desc = spec.get("description", "").strip()
    defs = "\n\n".join(ctx.lemmas)
    mod_doc = f"""/-!
# {spec.get('title', name)} (false)

Generated by `scripts/cex2lean.py` from `{spec.get('_path', '')}`. Do not edit by hand.

{hdr_desc}

Counterexample: graph6 `{g6}` ({ctx.n} vertices, {G.number_of_edges()} edges).
{chr(10).join('* ' + r for r in report)}
-/"""
    return f"""import S1Proofs.Common.Refute
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

{mod_doc}

namespace S1Proofs.Gen.{name}

open SimpleGraph S1Proofs Finset

{conj}

{graph_block(ctx)}

{defs}

{theorem}

end S1Proofs.Gen.{name}
"""


def check_bounds_suffice(concl, bounds, ctx):
    """With only the proved bounds (a user witness may be larger than the minimum),
    the conclusion must still fail; otherwise linarith could not close the proof."""
    by_term = {}
    for _, kind, val, term in bounds:
        by_term[term] = val
    override = {}
    for ph, (k, a) in concl.atoms.items():
        t = INV[k].term(ctx.gname, a)
        if t in by_term:
            override[ph] = Fraction(by_term[t])
    holds, _, _ = evaluate(concl, ctx, override)
    if holds:
        sys.exit("error: the proved bounds are too weak to refute the conclusion "
                 "(is a witness set in [witnesses] larger than needed?)")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("spec", nargs="?", help="conjecture spec (.toml)")
    ap.add_argument("-o", "--out", help="output .lean file (default: stdout)")
    ap.add_argument("--list", action="store_true", help="list supported invariants and properties")
    a = ap.parse_args()
    if a.list:
        print("Invariants (use in relations):")
        for k, v in INV.items():
            print(f"  {k:12} {v.doc}")
        print("Properties (use as the whole conclusion):")
        for k, v in PROPS.items():
            print(f"  {k:22} {v[0]}")
        print("Class conditions: tree, connected, n > k, n >= k")
        return
    if not a.spec:
        ap.error("give a spec file")
    with open(a.spec, "rb") as f:
        spec = tomllib.load(f)
    spec["_path"] = a.spec
    out = generate(spec)
    if a.out:
        with open(a.out, "w") as f:
            f.write(out)
        print(f"wrote {a.out}", file=sys.stderr)
    else:
        print(out)


if __name__ == "__main__":
    main()
