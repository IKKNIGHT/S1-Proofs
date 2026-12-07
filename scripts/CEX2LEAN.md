# `cex2lean.py`: counterexample to Lean refutation

Write a short spec naming a graph and a conjecture, and get a Lean file that proves the conjecture false.

```
python3 scripts/cex2lean.py scripts/specs/WOWII358.toml -o Problems/Generated/WOWII358.lean
lake build Problems.Generated.WOWII358
```

The tool first checks, in Python, that the graph really is a counterexample (class conditions and premises
hold, the conclusion fails) and refuses otherwise. Then it writes a file with:

* the graph as an edge list and its `DistCert` distance matrix,
* `def Conjecture : Prop`, the statement over all graphs on `Fin n`,
* one lemma per invariant value, proved only in the direction the refutation needs
  (for a minimum like `γₜ`: an upper bound comes from a witness set, a lower bound from checking every set of
  one size smaller),
* `theorem not_conjecture : ¬ Conjecture`, which combines those bounds with `linarith`.

Every finite check is kernel `decide` (or `decide +kernel` for the larger enumerations), so the main theorem
uses only `propext`, `Classical.choice` and `Quot.sound`. The generic glue is in
`S1Proofs/Common/Refute.lean`.

## Spec format (TOML)

```toml
name       = "WOWII358"                       # Lean namespace S1Proofs.Gen.<name>
title      = "Written on the Wall II, Conjecture 358"
description = "For every tree T on n > 2 vertices, ..."   # optional, goes into the docstring
graph6     = "RhCGGCGOC??@?@??_?G?@??C?@??O?"
graph_name = "Q3"                             # optional
class      = ["tree", "n > 2"]                # tree | connected | n > k | n >= k (order kept)
premises   = ["maxDistEven = gamma"]          # optional
conclusion = "eccC/2 + isolates(S) <= gammaT" # a relation, or a property name

[witnesses]                                   # optional: pin a witness set for an upper bound
gammaT = [0, 1, 4, 5, 6, 10, 13, 14, 15]
```

Relations are linear: invariants and numbers joined with `+`, `-`, and multiplication or division by numbers,
compared with `<=`, `>=`, `<`, `>` or `=`. They are stated over `ℝ` in Lean.

`python3 scripts/cex2lean.py --list` prints what is supported:

| Invariant | Meaning | Bounds |
|---|---|---|
| `n`, `m` | vertices, edges | exact |
| `radius`, `diam`, `eccC` | radius, diameter, eccentricity of the center | exact (via `DistCert`) |
| `maxDistEven` | max over `v` of #vertices at even distance from `v` | exact |
| `leaves`, `support` | number of leaves / support vertices | exact |
| `isolates(X)` | isolated vertices of `⟨X⟩`, `X` ∈ `S`, `L`, `S+L` | exact |
| `comp(X)` | components of `⟨X⟩` | lower bound only |
| `gamma`, `gammaT` | domination / total domination number | upper (witness), lower (enumeration) |

Properties usable as the whole conclusion: `wellTotallyDominated` (refuted by two minimal total dominating sets
of different sizes).

## Checked so far

`scripts/specs/*.toml` regenerates the WOWII 319, 358 and 359 refutations (358/359 also with `ecc(C)` read as
the radius) into `Problems/Generated/`. `Problems/Generated/SameStatements.lean` proves each generated
`Conjecture` is the same proposition as the hand-written one in `Problems/WOWII319` and `Problems/WOWII358_359`.
Each generated file compiles in about 15–25 s once Mathlib is built.

`scripts/test_cex2lean.sh` reruns all of this, plus the toy examples in `scripts/specs/examples/` and a check
that a non-counterexample is refused.

## Adding an invariant

Add an entry to `INV` in `cex2lean.py`: a Python evaluator, the Lean term, and a `prove` function that emits
lemmas and returns `(lemma, "eq" | "le" | "ge", value)`. If the Lean side needs a new generic lemma, put it in
`Refute.lean` and keep its hypotheses `decide`-able.

## Limits

* Lower bounds for `gamma`/`gammaT` enumerate all `C(n, k-1)` sets; fine for small `k` and `n` (about 10⁴ sets
  is quick), slow beyond that.
* Only linear relations; no `sqrt`, products of invariants, `max`/`min`.
* Graph invariants only; integer witnesses (OEIS-style) are not covered yet.
