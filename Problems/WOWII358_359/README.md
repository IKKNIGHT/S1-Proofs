# Graffiti.pc (WOWII) Conjectures 358 and 359: **false**

**Status:** Disproved, and the disproof is checked in Lean ([`Proof.lean`](Proof.lean), no `sorry`; axioms are only `propext`, `Classical.choice`, `Quot.sound`).
**Novelty:** *Re-proof, not new.* After finding the counterexample ourselves we found the same tree in
[anaxia-research/eCY](https://github.com/anaxia-research/eCY) (D. Bhattacharjee, 2026). That paper proves
an infinite family by hand and checks it in core Lean. Ours is an independent check against Mathlib's definitions.

## Statements
For every tree `T` on `n > 2` vertices, Graffiti.pc conjectured:

* **358:** `γₜ(T) ≥ ecc(C)/2 + isolates(⟨S⟩)`
* **359:** `γₜ(T) ≥ ecc(C)/2 + comp(⟨S ∪ L⟩)`

Here `γₜ` is the total domination number, `C` is the center, `S` the support vertices (those adjacent to a leaf), `L` the leaves, and
`isolates(⟨X⟩)` / `comp(⟨X⟩)` count the isolated vertices / connected components of the subgraph induced by `X`.

## Counterexample
`Q₃`, a tree on 19 vertices (graph6 `RhCGGCGOC??@?@??_?G?@??C?@??O?`): a center `0` with two legs
`0-1-2-3-4-5-6-7` and `0-10-11-12-13-14-15-16`, plus pendant vertices `9` (on 1), `8` (on 4), `18` (on 10), `17` (on 13).

| quantity | value |
|---|---|
| center `C` | `{0}`, eccentricity 7 = radius |
| `S` (support vertices) | `{1,4,6,10,13,15}`; no two adjacent, so `isolates(⟨S⟩) = 6` |
| components of `⟨S ∪ L⟩` | the 6 pendant edges, so `comp = 6` |
| `γₜ(Q₃)` | 9, witnessed by `{0,1,4,5,6,10,13,14,15}` (brute force in `verify.py` shows none of size 8) |
| right side | `7/2 + 6 = 9.5 > 9` |

The center is a single vertex, so the counterexample works whether `ecc(C)` means the eccentricity of the set `C` or the radius.
The Lean file proves all four variants (`not_conjecture358`, `not_conjecture359`, `not_conjecture358_radius`, `not_conjecture359_radius`).

## How it was found
Exhaustive search over all trees with 3 to 20 vertices (`search_trees.c`, which computes `γₜ` with a tree DP).
`Q₃` is the smallest counterexample. Three more counterexamples have 20 vertices.

## How the Lean proof works
* Distances come from a BFS *potential certificate* (`S1Proofs/Common/GraphCert.lean`). A table `D` that is 0 on the diagonal,
  changes by at most 1 along edges, and decreases toward the source from every vertex equals the true distance.
  Every finite check runs through `decide` in the kernel; no `native_decide` is used.
* `IsTree` comes from connectivity plus `|E| = n − 1`, with `|E|` taken from the degree sum.
* `γₜ ≤ 9` comes from the explicit set; only this upper bound is needed.
* `comp(⟨S ∪ L⟩) ≥ 6` comes from a labelling that is constant along the edges of `⟨S ∪ L⟩` and separates 6 representatives.
