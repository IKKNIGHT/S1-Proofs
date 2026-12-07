# Graffiti.pc (WOWII) Conjecture 169: **true**

**Status:** Proved for all connected graphs on at least 2 vertices; Lean-checked ([`Proof.lean`](Proof.lean), no `sorry`; standard axioms only).
**Novelty:** *Re-proof, not new.* The WOWII list (and DeepMind's formal-conjectures) had it as open. We found the proof ourselves, then
found that others had already posted Lean proofs in 2026, for example
[EvanDashRust/Conjecture-Killers](https://github.com/EvanDashRust/Conjecture-Killers) and [vjdad4m/maths](https://github.com/vjdad4m/maths).
Ours is an independent proof on top of Mathlib.

## Statement
For a connected graph `G`, `Ls(G) ≥ 1 + max_v de(v) − min_v de(v)`. `Ls` is the maximum number of leaves of a spanning tree,
and `de(v)` is the number of vertices at even distance from `v`, counting `v`.
(For `n = 1` the statement fails trivially, since `Ls = 0`, so we assume `n ≥ 2`.)

Lean: `conjecture169' : 1 + (max de) − (min de) ≤ Ls G` (in `ℤ`), via `conjecture169 : 1 + de u ≤ Ls G + de w` for all `u, w`.

## Proof
Take a breadth-first spanning tree `T` rooted at `r`. Every edge of `T` joins a vertex at even distance from `r` (set `A`, `|A| = de(r)`)
to one at odd distance (set `B`).

* **Leaves in `A`:** each non-leaf `a ∈ A` has a child in `B`, and the child can be chosen different from one fixed child `c₀` of `r`.
  (If `a = r`, its degree is ≥ 2 and it has no parent. If `a ≠ r`, then `c₀`'s parent is `r ≠ a`.) Children determine their parents,
  so this map is injective into `B ∖ {c₀}`. Hence `#leaves ≥ |A| − (|B| − 1) = 1 + 2de(r) − n`.
* **Leaves in `B`:** each non-leaf `b ∈ B` has a child in `A ∖ {r}`, so `#leaves ≥ 1 + n − 2de(r)`.

Rooting at a maximiser `u` of `de` and a minimiser `w` gives `Ls ≥ 1 + 2de(u) − n` and `Ls ≥ 1 + n − 2de(w)`. Their average is
`1 + de(u) − de(w)`. ∎

The BFS-tree construction and its tree proof live in `S1Proofs/Common/BFSTree.lean` and are reused for Conjecture 162.
