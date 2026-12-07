# Graffiti.pc (WOWII) Conjecture 162: **true**

**Status:** Proved for all connected graphs on at least 2 vertices; Lean-checked ([`Proof.lean`](Proof.lean), no `sorry`; standard axioms only).
**Novelty:** *Re-proof.* WOWII lists it as open. A proof (informal, in Japanese) appears in
[takumayellow/math-autoresearch](https://github.com/takumayellow/math-autoresearch) (paper p0010, July 2026).
We found the argument independently. We know of no earlier Lean formalization, but did not search exhaustively.

## Statement
For a connected graph `G`: `Ls(G) ≥ freq(min_v l(v)) · ⌊1/δ(G)⌋`, where
`l(v)` is the independence number of the neighbourhood of `v`, `freq(min l)` is the number of vertices attaining the minimum of `l`,
`δ` is the minimum degree, and `Ls` is the maximum number of leaves of a spanning tree.

## Proof
* If `δ ≥ 2`, then `⌊1/δ⌋ = 0` and there is nothing to prove. So assume `δ = 1`.
* A leaf has `l = 1`, and every vertex has `l ≥ 1`, so the left side counts the vertices with `l(v) = 1`. Every such vertex is
  **simplicial**: its neighbourhood is a clique, since two non-adjacent neighbours would give `l ≥ 2`.
* Pick a non-simplicial root `r` and a BFS spanning tree. A simplicial `w ≠ r` is never a parent. If `par(u) = w`, then `u` and `par(w)`
  are both neighbours of `w`, hence adjacent, so `dist(r,u) ≤ dist(r,par w) + 1 = dist(r,w) = dist(r,u) − 1`, a contradiction.
  So every simplicial vertex is a leaf of the tree.
* If every vertex is simplicial, the same argument shows `G` is complete, and `δ = 1` forces `G = K₂`. Both of its vertices are leaves. ∎
