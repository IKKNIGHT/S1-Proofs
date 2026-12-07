import S1Proofs.Common.Invariants
import Mathlib.Data.Fin.VecNotation

/-!
# Written on the Wall II, Conjecture 319 (false)

**Conjecture 319 (Graffiti.pc).** If `G` is a connected graph on `n > 1` vertices
and `max_v dist_even(v) = γ(G)`, then `G` is *well totally dominated*: all
minimal total dominating sets of `G` have the same size.

Here `dist_even(v)` is the number of vertices at even distance from `v`
(including `v`) and `γ(G)` is the domination number.

**Counterexample** (found independently of, and matching, the one in
anaxia-research/eCY): `G₃` = a triangle `c₁c₂c₃`, a hub `x`, and three paths
`x - pᵢ - qᵢ - cᵢ` (10 vertices). Every vertex has `dist_even = 4`, `γ(G₃) = 4`,
and `{x, p₁, c₂, c₃}` and `{p₁, p₂, p₃, q₁, q₂, q₃}` are minimal total dominating
sets of sizes 4 and 6.

Vertex numbering: `c₁ c₂ c₃ = 0 1 2`, `x = 3`, `p₁ q₁ = 4 5`, `p₂ q₂ = 6 7`,
`p₃ q₃ = 8 9`.
-/

namespace S1Proofs.WOWII319

open SimpleGraph S1Proofs Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` dominates `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating (D : Finset V) : Prop := ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- The domination number `γ(G)`. -/
noncomputable def dominationNumber : ℕ := sInf {n | ∃ D : Finset V, D.card = n ∧ IsDominating G D}

/-- `dist_even(v)`: the number of vertices at even distance from `v` (including `v`). -/
noncomputable def distEven (v : V) : ℕ := (univ.filter fun w => Even (G.dist v w)).card

/-- A minimal total dominating set: total dominating, and no proper subset obtained by
deleting one vertex is. -/
def IsMinimalTDS (D : Finset V) : Prop :=
  IsTotalDominating G D ∧ ∀ v ∈ D, ¬ IsTotalDominating G (D.erase v)

/-- `G` is well totally dominated: all minimal total dominating sets have the same size. -/
def WellTotallyDominated : Prop :=
  ∀ D₁ D₂ : Finset V, IsMinimalTDS G D₁ → IsMinimalTDS G D₂ → D₁.card = D₂.card

/-- **WOWII Conjecture 319**, as stated on the list. -/
def Conjecture319 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 < n → G.Connected →
    univ.sup (distEven G) = dominationNumber G → WellTotallyDominated G

/-- Edge list of `G3` (graph6 `IwEGaCOGG`). -/
def G3Edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 5), (1, 2), (1, 7), (2, 9), (3, 4), (3, 6), (3, 8), (4, 5), (6, 7), (8, 9)]

/-- The graph `G3` on `Fin 10`. -/
def G3 : SimpleGraph (Fin 10) where
  Adj i j := (i.val, j.val) ∈ G3Edges ∨ (j.val, i.val) ∈ G3Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G3.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val, j.val) ∈ G3Edges ∨ (j.val, i.val) ∈ G3Edges))

/-- BFS distance matrix of `G3` (certified by `DistCert`). -/
def G3Dist : Fin 10 → Fin 10 → ℕ := ![
    ![0, 1, 1, 3, 2, 1, 3, 2, 3, 2],
    ![1, 0, 1, 3, 3, 2, 2, 1, 3, 2],
    ![1, 1, 0, 3, 3, 2, 3, 2, 2, 1],
    ![3, 3, 3, 0, 1, 2, 1, 2, 1, 2],
    ![2, 3, 3, 1, 0, 1, 2, 3, 2, 3],
    ![1, 2, 2, 2, 1, 0, 3, 3, 3, 3],
    ![3, 2, 3, 1, 2, 3, 0, 1, 2, 3],
    ![2, 1, 2, 2, 3, 3, 1, 0, 3, 3],
    ![3, 3, 2, 1, 2, 3, 2, 3, 0, 1],
    ![2, 2, 1, 2, 3, 3, 3, 3, 1, 0]]

lemma G3_distCert : DistCert G3 G3Dist where
  zero := by decide
  lip := by decide
  desc := by decide

lemma G3_distEven (v : Fin 10) : distEven G3 v = 4 := by
  unfold distEven
  simp only [G3_distCert.dist_eq]
  revert v; decide

lemma G3_sup_distEven : univ.sup (distEven G3) = 4 := by
  have : distEven G3 = fun _ => 4 := funext G3_distEven
  rw [this]
  decide

lemma G3_dominating : IsDominating G3 ({3, 0, 1, 2} : Finset (Fin 10)) := by
  unfold IsDominating; decide

lemma G3_no_three_dominating : ∀ a b c : Fin 10, ¬ IsDominating G3 {a, b, c} := by
  unfold IsDominating; decide

lemma G3_no_small_dominating :
    ∀ D : Finset (Fin 10), D.card ≤ 3 → ¬ IsDominating G3 D := by
  intro D hD hdom
  obtain ⟨D', hDD', hcard⟩ := Finset.exists_superset_card_eq hD (by simp)
  obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 hcard
  apply G3_no_three_dominating a b c
  intro v
  rcases hdom v with h | ⟨w, hw, hadj⟩
  · exact Or.inl (hDD' h)
  · exact Or.inr ⟨w, hDD' hw, hadj⟩

lemma G3_dominationNumber : dominationNumber G3 = 4 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, rfl, G3_dominating⟩
  · refine le_csInf ⟨4, _, rfl, G3_dominating⟩ ?_
    rintro n ⟨D, rfl, hD⟩
    by_contra h
    exact G3_no_small_dominating D (by omega) hD

lemma G3_minimal4 : IsMinimalTDS G3 ({3, 4, 1, 2} : Finset (Fin 10)) := by
  unfold IsMinimalTDS IsTotalDominating; decide

lemma G3_minimal6 : IsMinimalTDS G3 ({4, 6, 8, 5, 7, 9} : Finset (Fin 10)) := by
  unfold IsMinimalTDS IsTotalDominating; decide

theorem not_conjecture319 : ¬ Conjecture319 := by
  intro h
  have hw := h 10 G3 (by decide) G3_distCert.connected
    (by rw [G3_sup_distEven, G3_dominationNumber])
  have := hw _ _ G3_minimal4 G3_minimal6
  exact absurd this (by decide)

end S1Proofs.WOWII319
