# Tools that would make finding and proving these problems easier

These ideas come from what actually slowed this round down.

## 1. "Is it still open?" checker
**Pain:** the biggest cost was finding out that a problem had been solved weeks earlier: a counterexample on GitHub,
a proof in a Japanese preprint, a Lean file in someone's repo.
**Tool:** given a problem ID (WOWII 358, Erdős 647, OEIS A262824), search GitHub code, arXiv, Zenodo, the Palomar registry,
formal-conjectures and teorth/erdosproblems, and return a dated status card with links: "claimed solved by X (Lean, CI green)",
"attempt without Lean", or "nothing found". Run it before any work starts and again before publishing.
**Status:** built in [`tools/still_open`](../tools/still_open) (Palomar not covered).

## 2. Counterexample-to-Lean compiler
**Status:** built for graph conjectures: `scripts/cex2lean.py` ([docs](../scripts/CEX2LEAN.md)). Integer witnesses are still to do.
**Pain:** every disproof had the same shape: a concrete graph or number, invariant values, and a finite check.
**Tool:** feed it a graph6 string (or integer witness) and a conjecture template. It emits a Lean file with the graph,
a certified distance matrix (we already have `scripts/lean_graph.py` + `DistCert`), witness sets for upper bounds, and
`decide`-friendly lower bounds. A WOWII 358/319-style refutation would then take minutes instead of an hour.

## 3. Invariant library with "computable twin" lemmas
**Pain:** each invariant (total domination, `Ls`, induced tree number, `dist_even`, …) needed a hand-written bridge between the
Mathlib-style definition (an `sInf`/`sSup` over sets) and something `decide` can evaluate.
**Tool:** a Lean library where each invariant comes with a computable version, a proof that the two agree, and a fast
evaluator, like the `computable_*` definitions in formal-conjectures but proved equal. Upstreamable to Mathlib.

## 4. Graffiti-style conjecture sweeper
**Pain:** we wrote three separate C programs for different invariant families.
**Tool:** one engine (C/Rust) with a plug-in invariant table that streams `geng`/`gentreeg` output, evaluates any inequality written in a
small DSL (`gt >= ecc(C)/2 + isolates(S)`), and records the smallest counterexamples plus tight cases. Pair it with idea 2 for automatic Lean output.

## 5. Proof-sketch to Lean-skeleton assistant
**Pain:** the true conjectures (162, 169) had 10-line informal proofs but needed about 250 lines of Lean, mostly plumbing
(BFS trees, parent maps, counting injections).
**Tool:** a library of reusable proof patterns ("BFS tree from root r", "injection from non-leaves into children",
"double counting over a bipartition") plus an assistant that turns an informal proof into a Lean skeleton built from those patterns,
leaving only small `sorry`s to fill in.

## 6. Offline Mathlib cache mirror
**Pain:** the sandbox could not reach `cache.mathlib.org`, so Mathlib was compiled from source (about 45 minutes).
**Tool:** a pre-built Mathlib cache in GitHub Releases (which were reachable), or a devcontainer image with Mathlib already built.
**Status:** built. See `scripts/setup-lean.sh` and `.github/workflows/mathlib-cache.yml`.

## 7. Distributed search runner with certificates
**Pain:** searches to 10⁹ or over 10-vertex graphs are fine on one machine, but going further (11–12 vertices, 10¹¹) needs sharding and
a way for anyone to trust the claim "no counterexample up to N".
**Tool:** a job runner that shards searches (`geng res/mod`, integer ranges), stores per-shard hashes and counts, and publishes a
reproducible manifest. A negative result then becomes a citable artifact instead of a sentence in a README.

## 8. Problem-mining dashboard
**Pain:** choosing which of about 1,000 open statements to try was guesswork.
**Tool:** rank open problems by signals of tractability: finite or decidable form, small search space, the date it was last checked,
how many groups are working on it (GitHub activity), and whether a Lean statement already exists. Show the least-mined, most-checkable ones first.
