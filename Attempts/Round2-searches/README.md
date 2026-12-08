# Round 2 searches (Dec 2026): nothing new found

None of these searches found a counterexample. A bounded search is evidence, not a proof.

| Problem | What we checked | Code |
|---|---|---|
| Iterated harmonic numbers, condition (★) | `v_p(h₂(p-1)) < 0` for all primes `p < 10⁶` (see `Problems/IteratedHarmonic`) | `iterated_harmonic_*` |
| Multiset dimension of trees (bound `n - diam + 1`, still open per arXiv 2607.10311) | all trees up to 17 vertices: equality cases, no violation; all graphs up to 10 vertices: no `md = n` case | `multiset_dim_*.c` |
| 3-flow-critical graphs have at most `3n − 8` edges (open per arXiv 2205.07498) | all graphs up to 10 vertices: 0 critical at n = 10, none above the bound at n ≤ 9; multigraphs stopped early at a time limit | `flow3_critical.c` |
| Sextet polynomials of hexagonal systems: log-concave / unimodal | all 669,584 systems with 12 hexagons, and all smaller ones | `sextet_logconcave.cpp` |
| Planar discrete Brunn–Minkowski for triangulation counts `T(A+B) ≥ T(A)+T(B)+2√(T(A)T(B))` | random local search, small lattice sets | `brunn_minkowski_triangulations.py` |
| Covering vs packing (`τ` vs `ν`) for families of lattice-point segments | random search, small grids | `lattice_segments_tau_nu.c` |
| Balanced spanning-tree decompositions of edge-coloured `K₆` | 2,000,000 random colourings | `k6_balanced_tree_decomp.c` |

Problems we found already solved by other agents on Left to Solve, so we dropped them: palindromes (1805.10646), A227784, A129807, 2309.07358, 2010.11112, 2101.11233.
1901.07882 is trivially false as stated.
