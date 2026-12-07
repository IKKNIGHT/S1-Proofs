import S1Proofs.Common.Invariants
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation

/-!
# Support library for generated counterexample files

`scripts/cex2lean.py` turns a concrete graph plus a conjecture into a Lean file.
Every invariant value in such a file is proved by one of the generic lemmas
below, whose remaining hypotheses are finite statements closed by kernel
`decide` (no `native_decide`).

* distances, eccentricities, radius, diameter, center: through a `DistCert`;
* "least size of a set with property `P`" invariants (domination numbers):
  upper bounds from a witness set, lower bounds from exhausting all sets of
  one size below (for upward-closed `P`);
* trees and edge counts: through the degree sum.
-/

namespace S1Proofs

open SimpleGraph Finset

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` dominates `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating (D : Finset V) : Prop := ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

instance : DecidablePred (IsDominating G) := fun D =>
  inferInstanceAs (Decidable (∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w))

instance : DecidablePred (IsTotalDominating G) := fun D =>
  inferInstanceAs (Decidable (∀ v, ∃ w ∈ D, G.Adj v w))

/-- The domination number `γ(G)`. -/
noncomputable def dominationNumber : ℕ :=
  sInf {n | ∃ D : Finset V, D.card = n ∧ IsDominating G D}

/-- `dist_even(v)`: the number of vertices at even distance from `v` (including `v`). -/
noncomputable def distEven (v : V) : ℕ := (univ.filter fun w => Even (G.dist v w)).card

/-- A minimal total dominating set: total dominating, and deleting any one vertex breaks it. -/
def IsMinimalTDS (D : Finset V) : Prop :=
  IsTotalDominating G D ∧ ∀ v ∈ D, ¬ IsTotalDominating G (D.erase v)

instance : DecidablePred (IsMinimalTDS G) := fun D =>
  inferInstanceAs (Decidable (IsTotalDominating G D ∧ ∀ v ∈ D, ¬ IsTotalDominating G (D.erase v)))

/-- `G` is well totally dominated: all minimal total dominating sets have the same size. -/
def WellTotallyDominated : Prop :=
  ∀ D₁ D₂ : Finset V, IsMinimalTDS G D₁ → IsMinimalTDS G D₂ → D₁.card = D₂.card

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma isDominating_mono {A B : Finset V} (hAB : A ⊆ B) (h : IsDominating G A) :
    IsDominating G B := fun v => (h v).imp (fun h => hAB h) fun ⟨w, hw, hv⟩ => ⟨w, hAB hw, hv⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma isTotalDominating_mono {A B : Finset V} (hAB : A ⊆ B) (h : IsTotalDominating G A) :
    IsTotalDominating G B := fun v => let ⟨w, hw, hv⟩ := h v; ⟨w, hAB hw, hv⟩

end Defs

/-! ### Least size of a set with an upward-closed property -/

section MinCard

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- An upper bound on `sInf {n | ∃ D, D.card = n ∧ P D}` from a witness. -/
lemma sInf_card_le {P : Finset V → Prop} (D : Finset V) (hD : P D) :
    sInf {n | ∃ D : Finset V, D.card = n ∧ P D} ≤ D.card :=
  Nat.sInf_le ⟨D, rfl, hD⟩

/-- A lower bound on `sInf {n | ∃ D, D.card = n ∧ P D}` for upward-closed `P`: it is enough
that no set of size exactly `k` (`k ≤ |V|`) has `P`, and that some set has `P`. -/
lemma lt_sInf_card {P : Finset V → Prop} [DecidablePred P]
    (hmono : ∀ A B : Finset V, A ⊆ B → P A → P B) (k : ℕ) (hk : k ≤ Fintype.card V)
    (hex : ∃ D, P D) (h : ∀ D ∈ (univ : Finset V).powersetCard k, ¬ P D) :
    k < sInf {n | ∃ D : Finset V, D.card = n ∧ P D} := by
  obtain ⟨D₀, hD₀⟩ := hex
  have hne : {n | ∃ D : Finset V, D.card = n ∧ P D}.Nonempty := ⟨_, D₀, rfl, hD₀⟩
  obtain ⟨D, hDc, hD⟩ := Nat.sInf_mem hne
  rw [← hDc]
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨E, hDE, hE⟩ := Finset.exists_superset_card_eq hle (by simpa using hk)
  exact h E (mem_powersetCard.2 ⟨subset_univ _, hE⟩) (hmono D E hDE hD)

end MinCard

/-! ### Values read off a distance certificate -/

section Dist

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : V → V → ℕ}

lemma DistCert.radius_eq [Nonempty V] (h : DistCert G D) {r : ℕ} (v₀ : V)
    (h₀ : univ.sup (D v₀) = r) (hall : ∀ v, r ≤ univ.sup (D v)) : G.radius = r := by
  apply le_antisymm
  · calc G.radius ≤ G.eccent v₀ := radius_le_eccent
      _ = r := by rw [h.eccent_eq, h₀]
  · refine le_iInf fun v => ?_
    rw [h.eccent_eq]
    exact_mod_cast hall v

lemma DistCert.ediam_eq [Nonempty V] (h : DistCert G D) {d : ℕ}
    (hle : ∀ u v, D u v ≤ d) (hge : ∃ u v, D u v = d) : G.ediam = d := by
  rw [ediam_eq_iSup_iSup_edist]
  apply le_antisymm
  · exact iSup_le fun u => iSup_le fun v => by rw [h.edist_eq]; exact_mod_cast hle u v
  · obtain ⟨u, v, huv⟩ := hge
    exact le_iSup_of_le u (le_iSup_of_le v (by rw [h.edist_eq, huv]))

lemma DistCert.diam_eq [Nonempty V] (h : DistCert G D) {d : ℕ}
    (hle : ∀ u v, D u v ≤ d) (hge : ∃ u v, D u v = d) : G.diam = d := by
  rw [diam, h.ediam_eq hle hge]; rfl

lemma DistCert.center_eq [Nonempty V] (h : DistCert G D) {r : ℕ} (hr : G.radius = r) :
    G.center = ↑(univ.filter fun v => univ.sup (D v) = r) := by
  ext v
  simp only [mem_center_iff, hr, h.eccent_eq, coe_filter, mem_univ, true_and,
    Set.mem_setOf_eq]
  exact_mod_cast Iff.rfl

lemma DistCert.eccSet_eq (h : DistCert G D) (S : Finset V) (e : ℕ)
    (hub : ∀ v, ∃ c ∈ S, D v c ≤ e) (hlb : ∃ v, ∀ c ∈ S, e ≤ D v c) :
    eccSet G ↑S = e := by
  apply le_antisymm
  · refine iSup_le fun v => ?_
    obtain ⟨c, hc, hvc⟩ := hub v
    refine (iInf₂_le c (by simpa using hc)).trans ?_
    rw [h.edist_eq]; exact_mod_cast hvc
  · obtain ⟨v, hv⟩ := hlb
    refine le_iSup_of_le v (le_iInf₂ fun c hc => ?_)
    rw [h.edist_eq]; exact_mod_cast hv c (by simpa using hc)

variable [DecidableEq V] [DecidableRel G.Adj]

lemma DistCert.distEven_eq (h : DistCert G D) (v : V) :
    distEven G v = (univ.filter fun w => Even (D v w)).card := by
  unfold distEven
  simp only [h.dist_eq]

lemma DistCert.distEven_funext (h : DistCert G D) :
    distEven G = fun v => (univ.filter fun w => Even (D v w)).card :=
  funext h.distEven_eq

end Dist

/-! ### Trees and edge counts from the degree sum -/

section Degrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma edgeFinset_card_of_degree_sum {m : ℕ} (hs : ∑ v, G.degree v = 2 * m) :
    G.edgeFinset.card = m := by
  have := G.sum_degrees_eq_twice_card_edges
  omega

lemma isTree_of_distCert [Nonempty V] {D : V → V → ℕ} (h : DistCert G D)
    (hs : ∑ v, G.degree v + 2 = 2 * Fintype.card V) : G.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨h.connected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  have := G.sum_degrees_eq_twice_card_edges
  omega

end Degrees

end S1Proofs
