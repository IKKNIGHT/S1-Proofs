import S1Proofs.Common.Invariants
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Written on the Wall II, Conjectures 358 and 359 (both false)

Graffiti.pc conjectured, for every tree `T` on `n > 2` vertices:

* **358:** `γₜ(T) ≥ ecc(C)/2 + isolates(⟨S⟩)`
* **359:** `γₜ(T) ≥ ecc(C)/2 + comp(⟨S ∪ L⟩)`

where `γₜ` is the total domination number, `C` the center, `ecc(C)` the
eccentricity of the center, `S` the support vertices, `L` the leaves,
`isolates(⟨X⟩)` / `comp(⟨X⟩)` the number of isolated vertices / connected
components of the subgraph induced by `X`.

We refute both with a 19-vertex tree `Q3` (a spider with two legs of length 7
plus one pendant on vertices 1, 4, 10, 13). Its center is the single vertex `0`
with eccentricity 7, so the refutation holds whether `ecc(C)` is read as the
eccentricity of the set `C` or as the radius.
-/

namespace S1Proofs.WOWII358

open SimpleGraph S1Proofs

/-- Edge list of `Q3` (graph6 `RhCGGCGOC??@?@??_?G?@??C?@??O?`). -/
def Q3Edges : List (ℕ × ℕ) := [(0, 1), (0, 10), (1, 2), (1, 9), (2, 3), (3, 4), (4, 5), (4, 8), (5, 6), (6, 7), (10, 11), (10, 18), (11, 12), (12, 13), (13, 14), (13, 17), (14, 15), (15, 16)]

/-- The graph `Q3` on `Fin 19`. -/
def Q3 : SimpleGraph (Fin 19) where
  Adj i j := (i.val, j.val) ∈ Q3Edges ∨ (j.val, i.val) ∈ Q3Edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel Q3.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val, j.val) ∈ Q3Edges ∨ (j.val, i.val) ∈ Q3Edges))

/-- BFS distance matrix of `Q3` (certified by `DistCert`). -/
def Q3Dist : Fin 19 → Fin 19 → ℕ := ![
    ![0, 1, 2, 3, 4, 5, 6, 7, 5, 2, 1, 2, 3, 4, 5, 6, 7, 5, 2],
    ![1, 0, 1, 2, 3, 4, 5, 6, 4, 1, 2, 3, 4, 5, 6, 7, 8, 6, 3],
    ![2, 1, 0, 1, 2, 3, 4, 5, 3, 2, 3, 4, 5, 6, 7, 8, 9, 7, 4],
    ![3, 2, 1, 0, 1, 2, 3, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 5],
    ![4, 3, 2, 1, 0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 9, 6],
    ![5, 4, 3, 2, 1, 0, 1, 2, 2, 5, 6, 7, 8, 9, 10, 11, 12, 10, 7],
    ![6, 5, 4, 3, 2, 1, 0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 11, 8],
    ![7, 6, 5, 4, 3, 2, 1, 0, 4, 7, 8, 9, 10, 11, 12, 13, 14, 12, 9],
    ![5, 4, 3, 2, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12, 10, 7],
    ![2, 1, 2, 3, 4, 5, 6, 7, 5, 0, 3, 4, 5, 6, 7, 8, 9, 7, 4],
    ![1, 2, 3, 4, 5, 6, 7, 8, 6, 3, 0, 1, 2, 3, 4, 5, 6, 4, 1],
    ![2, 3, 4, 5, 6, 7, 8, 9, 7, 4, 1, 0, 1, 2, 3, 4, 5, 3, 2],
    ![3, 4, 5, 6, 7, 8, 9, 10, 8, 5, 2, 1, 0, 1, 2, 3, 4, 2, 3],
    ![4, 5, 6, 7, 8, 9, 10, 11, 9, 6, 3, 2, 1, 0, 1, 2, 3, 1, 4],
    ![5, 6, 7, 8, 9, 10, 11, 12, 10, 7, 4, 3, 2, 1, 0, 1, 2, 2, 5],
    ![6, 7, 8, 9, 10, 11, 12, 13, 11, 8, 5, 4, 3, 2, 1, 0, 1, 3, 6],
    ![7, 8, 9, 10, 11, 12, 13, 14, 12, 9, 6, 5, 4, 3, 2, 1, 0, 4, 7],
    ![5, 6, 7, 8, 9, 10, 11, 12, 10, 7, 4, 3, 2, 1, 2, 3, 4, 0, 5],
    ![2, 3, 4, 5, 6, 7, 8, 9, 7, 4, 1, 2, 3, 4, 5, 6, 7, 5, 0]]

lemma Q3_distCert : DistCert Q3 Q3Dist where
  zero := by decide
  lip := by decide
  desc := by decide

lemma Q3_isTree : Q3.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨Q3_distCert.connected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h := Q3.sum_degrees_eq_twice_card_edges
  have hs : ∑ v, Q3.degree v = 36 := by decide
  omega

lemma Q3_eccent (v : Fin 19) : Q3.eccent v = (Finset.univ.sup (Q3Dist v) : ℕ) :=
  Q3_distCert.eccent_eq v

lemma Q3_radius : Q3.radius = 7 := by
  apply le_antisymm
  · calc Q3.radius ≤ Q3.eccent 0 := radius_le_eccent
      _ = 7 := by rw [Q3_eccent]; decide
  · refine le_iInf fun v => ?_
    rw [Q3_eccent]
    have : ∀ v : Fin 19, 7 ≤ Finset.univ.sup (Q3Dist v) := by decide
    exact_mod_cast this v

lemma Q3_center : Q3.center = {0} := by
  ext v
  simp only [Set.mem_singleton_iff, mem_center_iff, Q3_radius, Q3_eccent]
  have : ∀ v : Fin 19, (Finset.univ.sup (Q3Dist v) = 7 ↔ v = 0) := by decide
  rw [← this v]
  exact_mod_cast Iff.rfl

lemma Q3_eccSet_center : eccSet Q3 Q3.center = 7 := by
  rw [Q3_center, eccSet]
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
  have : (⨆ v, Q3.edist v 0) = Q3.eccent 0 := by
    rw [eccent_def]; simp only [edist_comm]
  rw [this, Q3_eccent]
  decide

/-- An explicit total dominating set of size 9. -/
def Q3TDS : Finset (Fin 19) := {0, 1, 4, 5, 6, 10, 13, 14, 15}

lemma Q3_gammaT_le : totalDominationNumber Q3 ≤ 9 := by
  have h : IsTotalDominating Q3 Q3TDS := by unfold IsTotalDominating Q3TDS; decide
  simpa [Q3TDS] using totalDominationNumber_le Q3 h

lemma Q3_isolates : isolatesIn Q3 (supportVertices Q3) = 6 := by decide

/-- Component labels for `⟨S ∪ L⟩`: the six pendant edges `{1,9}, {4,8}, {6,7},
{10,18}, {13,17}, {15,16}`. -/
def Q3Label : Fin 19 → Fin 19
  | 9 => 1 | 8 => 4 | 7 => 6 | 18 => 10 | 17 => 13 | 16 => 15 | v => v

lemma Q3_components : 6 ≤ numComponents Q3 (↑(supportVertices Q3 ∪ leaves Q3) : Set (Fin 19)) := by
  refine le_numComponents Q3 Q3Label ?_ ![1, 4, 6, 10, 13, 15] ?_ ?_
  · intro v w hv hw hadj
    simp only [Finset.mem_coe] at hv hw
    revert v w
    decide
  · intro i; fin_cases i <;> decide
  · decide

/-- **WOWII Conjecture 358**, as stated on the list (for all trees with `n > 2`). -/
def Conjecture358 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree → 2 < n →
    ((eccSet T T.center).toNat : ℝ) / 2 + isolatesIn T (supportVertices T) ≤
      totalDominationNumber T

/-- **WOWII Conjecture 359**, as stated on the list (for all trees with `n > 2`). -/
def Conjecture359 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree → 2 < n →
    ((eccSet T T.center).toNat : ℝ) / 2 + numComponents T ↑(supportVertices T ∪ leaves T) ≤
      totalDominationNumber T

/-- Variant of 358 reading `ecc(C)` as the radius. -/
def Conjecture358_radius : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree → 2 < n →
    (T.radius.toNat : ℝ) / 2 + isolatesIn T (supportVertices T) ≤ totalDominationNumber T

/-- Variant of 359 reading `ecc(C)` as the radius. -/
def Conjecture359_radius : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree → 2 < n →
    (T.radius.toNat : ℝ) / 2 + numComponents T ↑(supportVertices T ∪ leaves T) ≤
      totalDominationNumber T

theorem not_conjecture358 : ¬ Conjecture358 := by
  intro h
  have := h 19 Q3 Q3_isTree (by norm_num)
  rw [Q3_eccSet_center, Q3_isolates] at this
  have h9 : (totalDominationNumber Q3 : ℝ) ≤ 9 := by exact_mod_cast Q3_gammaT_le
  norm_num at this
  linarith

theorem not_conjecture359 : ¬ Conjecture359 := by
  intro h
  have := h 19 Q3 Q3_isTree (by norm_num)
  rw [Q3_eccSet_center] at this
  have h9 : (totalDominationNumber Q3 : ℝ) ≤ 9 := by exact_mod_cast Q3_gammaT_le
  norm_num at this
  have h6 : (6 : ℝ) ≤ numComponents Q3 (↑(supportVertices Q3) ∪ ↑(leaves Q3)) := by
    have h := Q3_components
    rw [Finset.coe_union] at h
    exact_mod_cast h
  linarith

theorem not_conjecture358_radius : ¬ Conjecture358_radius := by
  intro h
  have := h 19 Q3 Q3_isTree (by norm_num)
  rw [Q3_radius, Q3_isolates] at this
  have h9 : (totalDominationNumber Q3 : ℝ) ≤ 9 := by exact_mod_cast Q3_gammaT_le
  norm_num at this
  linarith

theorem not_conjecture359_radius : ¬ Conjecture359_radius := by
  intro h
  have := h 19 Q3 Q3_isTree (by norm_num)
  rw [Q3_radius] at this
  have h9 : (totalDominationNumber Q3 : ℝ) ≤ 9 := by exact_mod_cast Q3_gammaT_le
  norm_num at this
  have h6 : (6 : ℝ) ≤ numComponents Q3 (↑(supportVertices Q3) ∪ ↑(leaves Q3)) := by
    have h := Q3_components
    rw [Finset.coe_union] at h
    exact_mod_cast h
  linarith

end S1Proofs.WOWII358
