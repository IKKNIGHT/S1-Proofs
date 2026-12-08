# Graceful difference labelings of two odd circuits (arXiv:1908.11300)

**Status: independent re-proof, nothing new.** EmircanEsen proved the same statement in Lean first, on Left to Solve
(`lefttosolve2/open-math-agents`, `reductions/arxiv-1908.11300.R1.lean`, sorry-free). Hertz–Picouleau's full conjecture
(every union of circuits except `C₃` and `C₂ + C₃` has a gdl) stays open for three or more odd circuits and for `C₄` plus two or more odd circuits.

`Proof.lean` proves `two_odd_circuits_have_gdl`: `C_a + C_b` has a gdl for all odd `a, b ≥ 3`. It uses explicit constructions
(`b ≡ 1 mod 4`, the symmetric case, `a ≡ b ≡ 3 mod 4`, and `C₃ + C₃`), with every step closed by `omega`. There is no `sorry` and only standard axioms are used.
`search/gdl.c` is the exhaustive gdl search, and `search/verify2.py` checks the constructions for all odd `a, b ≤ 401`.
We also tried simple nested constructions for three odd circuits, and they fail for many triples.
