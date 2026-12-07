# Graffiti.pc (WOWII) Conjecture 319: **false**

**Status:** Disproved, and the disproof is checked in Lean ([`Proof.lean`](Proof.lean), no `sorry`; standard axioms only).
**Novelty:** *Re-proof, not new.* The counterexample `G₃` is from [anaxia-research/eCY](https://github.com/anaxia-research/eCY) (2026).
We re-verified it against Mathlib definitions.

## Statement
If `G` is connected with `n > 1` vertices and `max_v dist_even(v) = γ(G)`, then `G` is *well totally dominated*:
all minimal total dominating sets have the same size. Here `dist_even(v)` counts the vertices at even distance from `v`, including `v`,
and `γ` is the domination number.

## Counterexample `G₃` (10 vertices)
A triangle `c₁c₂c₃` (vertices 0, 1, 2), a hub `x` (3), and paths `x-pᵢ-qᵢ-cᵢ` (`p₁q₁=4,5`, `p₂q₂=6,7`, `p₃q₃=8,9`).

* Every vertex has `dist_even = 4`, so the maximum is 4.
* `γ(G₃) = 4`: `{x, c₁, c₂, c₃}` dominates, and no set of 3 vertices does. Lean checks all triples by `decide`.
* `{x, p₁, c₂, c₃}` and `{p₁, p₂, p₃, q₁, q₂, q₃}` are both *minimal* total dominating sets (removing any vertex breaks total domination),
  with sizes 4 and 6.

So the hypothesis holds but `G₃` is not well totally dominated.
