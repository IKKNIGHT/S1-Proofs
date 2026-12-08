# S1-Proofs


Small open problems in mathematics, attacked with computer search and settled in **Lean 4 + Mathlib** where possible.

**Rules this repo follows**
* A problem counts as resolved only if Lean checks the proof with no `sorry`. Each `Problems/*/Proof.lean` file's main theorem depends only on
  the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All finite computations go through kernel `decide`; there is no `native_decide`.
* Full write-ups only for genuinely new findings; other folders just say nothing new was found.
* Every folder says whether the result is **new** or an **independent re-proof** of something someone else already did.
  Small open problems are being worked through quickly in 2026, often by AI-assisted groups, so we searched GitHub and arXiv before claiming anything.
* Searches that find nothing are reported as evidence, never as proofs.

## Status (round 1, Dec 2026)

| Problem | Result | Lean | New? | Folder |
|---|---|---|---|---|
| Graffiti.pc / WOWII 358 | **False** (19-vertex tree) | ✅ | re-proof (anaxia-research/eCY found it first) | [Problems/WOWII358_359](Problems/WOWII358_359) |
| WOWII 359 | **False** (same tree) | ✅ | re-proof | [Problems/WOWII358_359](Problems/WOWII358_359) |
| WOWII 319 | **False** (10-vertex graph) | ✅ | re-proof (eCY) | [Problems/WOWII319](Problems/WOWII319) |
| WOWII 169 | **True** for n ≥ 2 | ✅ | re-proof (others posted Lean proofs in 2026) | [Problems/WOWII169](Problems/WOWII169) |
| WOWII 162 | **True** for n ≥ 2 | ✅ | re-proof of an informal 2026 proof; we found no earlier Lean formalization | [Problems/WOWII162](Problems/WOWII162) |
| WOWII 40, 133, 189, 199, 174, 177, 180 | open: no counterexample on all connected graphs with ≤ 9–10 vertices | — | — | [Attempts/WOWII-graph-searches](Attempts/WOWII-graph-searches) |
| WOWII 84 | solved elsewhere (lightninnng/graffiti84); we checked ≤ 10 vertices and wrote up the easy δ ≥ 2 case | — | — | [Attempts/WOWII-graph-searches](Attempts/WOWII-graph-searches) |
| OEIS A262824 (i), (ii) | open: no counterexample up to 10⁹ | — | — | [Attempts/Sun-sum-representations](Attempts/Sun-sum-representations) |
| OEIS A262880 (i), (ii) | open: no counterexample up to 10⁹ | — | — | same |
| OEIS A303656, A308734, A281976 | open: no counterexample up to 10⁹ | — | — | same |

**Nothing new this round.** All 5 Lean results re-check things others found first. The other 15 searches turned up nothing.

## Status (round 2, Dec 2026)

| Problem | Result | Lean | New? | Folder |
|---|---|---|---|---|
| Iterated harmonic numbers, `j = 2` (arXiv:2303.02832) | **general reduction**: the conjecture follows from (★) `v_p(h₂(p−1)) < 0` for all primes `p ≥ 3`; (★) checked for `p < 10⁶` | ✅ (reduction, all `n`) | partial result, likely new | [Problems/IteratedHarmonic](Problems/IteratedHarmonic) |
| Graceful difference labelings of `C_a + C_b`, `a, b` odd (arXiv:1908.11300) | **True** for all odd `a, b ≥ 3` | ✅ | re-proof (EmircanEsen on Left to Solve did it first) | [Problems/GDLTwoOddCircuits](Problems/GDLTwoOddCircuits) |
| 7 more problems (multiset dimension, 3-flow-critical graphs, sextet polynomials, …) | open: no counterexample in the ranges searched | — | — | [Attempts/Round2-searches](Attempts/Round2-searches) |

**Round 2: no problem fully solved.** The iterated-harmonic reduction is a real general proof, checked in Lean, but it needs (★), which is still open.

## Layout
```
S1Proofs/Common/      shared Lean: BFS distance certificates, graph invariants, BFS spanning trees
Problems/<name>/      Proof.lean (Lean statement + proof), README.md (write-up), search code
Attempts/<name>/      searches for problems that are still open: code, logs, write-up
scripts/lean_graph.py turns a graph6 string into Lean definitions plus a certified distance matrix
scripts/cex2lean.py   counterexample spec (graph6 + conjecture) -> Lean refutation; see scripts/CEX2LEAN.md
Problems/Generated/   files written by cex2lean.py (WOWII 319/358/359 regenerated as a test)
tools/still_open/     "is it still open?" checker: run it before starting a problem and before publishing
docs/TOOL-IDEAS.md    ideas for tools that would make this kind of work faster
```

## Building
Lean `v4.36.0`, Mathlib `v4.36.0` (see `lean-toolchain`, `lakefile.toml`).
```
lake exe cache get   # if your network can reach cache.mathlib.org
lake build
```
If it can't (for example in a sandbox that only reaches github.com), run `scripts/setup-lean.sh` instead of `lake exe cache get`.
It downloads the Lean toolchain and a prebuilt Mathlib from this repo's GitHub Releases, which takes a few minutes instead of the
45 or so that compiling Mathlib from source takes. The *Mathlib cache* workflow (`.github/workflows/mathlib-cache.yml`) publishes
a new release whenever `lean-toolchain` or `lake-manifest.json` changes; you can also start it by hand from the Actions tab.
Graph searches need nauty (`geng`, `gentreeg`, `copyg`) and a C compiler.
