# Graffiti.pc (WOWII) graph conjectures: computer searches (still open as far as we know)

These Graffiti.pc conjectures are marked open on *Written on the Wall II* and/or in DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures). We tested each one against
**every connected graph** up to the vertex counts below, using nauty's `geng`.
Nothing here is a proof. Whatever the search does not cover remains open.

| # | Statement (`G` connected) | Checked through | Counterexamples | Other work we found (not verified by us) |
|---|---|---|---|---|
| 40 | `f(G) ≥ ⌈(p(G) + b(G) + 1)/2⌉` (forest number, path-cover number, bipartite number) | 9 vertices (all 261,080 graphs) | none | notes in Kuberwastaken/c5-k4 |
| 84 | `tree(G) ≥ 2·rad(G)/δ(G)` | 10 vertices (all 11,716,571 graphs) | none | **solved**: complete Lean proof claimed in [lightninnng/graffiti84](https://github.com/lightninnng/graffiti84) |
| 133 | `path(G) ≥ rad(G) + l̄(G)^{cC4(G)}` | 10 vertices | none | attempt in txmy/ultra-mathematician |
| 189 | `max_v de(v) ≤ 1 + σ(G)` ⇒ Hamiltonian path | 10 vertices | none | — |
| 199 | `tree(G) − 2 ≤ κ(G)` ⇒ Hamiltonian path | 10 vertices | none | attempt in txmy/ultra-mathematician |
| 174 | `Ls(G) + b(G) ≥ n + max l(v) − 1` | 9 vertices | none | — |
| 177 | `Ls(G) + b(G) ≥ 2α(G) + σ(G)` | 9 vertices | none | listed open in takumayellow/math-autoresearch p0013 |
| 180 | `Ls(G) + b(G) ≥ 1 + α(G) + max de(v)` | 9 vertices | none | listed open in takumayellow/math-autoresearch p0013 |

Conjectures 162 and 169 were in the same search. Both turned out to be provable; see `Problems/WOWII162` and `Problems/WOWII169`.

**Our partial result on 84 (not new):** if `δ ≥ 2`, the conjecture is immediate. A shortest path from a vertex to a farthest vertex
is an induced path with `ecc + 1 ≥ rad + 1` vertices, so `tree ≥ rad + 1 > 2·rad/δ`. The hard case is `δ = 1`, which lightninnng/graffiti84 handles.

## Invariants (as in the Lean statements of formal-conjectures)
`f` largest induced forest, `b` largest induced bipartite subgraph, `p` minimum number of vertex-disjoint paths covering `V`,
`tree` largest induced tree, `path` largest induced path, `rad` radius, `δ` minimum degree, `σ` second-smallest degree,
`κ` vertex connectivity, `α` independence number, `l(v)` independence number of `N(v)`, `l̄` the average of `l`,
`cC4` = 1 if `G` has no 4-cycle (else 0), `de(v)` = number of vertices at even distance from `v`, and
`Ls` = maximum number of leaves of a spanning tree (computed as `n − γ_c` for `n ≥ 3`).

## Reproduce
```
gcc -O2 -o wow wow.c && gcc -O2 -o wow2 wow2.c
for n in $(seq 2 9); do nauty-geng -cq $n | ./wow 0; done      # 40, 84, 133, 189, 199
nauty-geng -cq 10 | ./wow 1                                   # 84, 133, 189, 199 (skips the slow path-cover DP)
for n in $(seq 2 9); do nauty-geng -cq $n | ./wow2; done       # 162, 169, 174, 177, 180
```
