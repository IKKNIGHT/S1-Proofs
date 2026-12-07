import S1Proofs.Common.GraphCert

/-!
# Graph invariants used in the Graffiti.pc (Written on the Wall II) conjectures

These follow the definitions on the WOWII list and in DeepMind's
`formal-conjectures` repository.
-/

namespace S1Proofs

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` is a total dominating set: every vertex has a neighbour in `D`. -/
def IsTotalDominating (D : Finset V) : Prop := ∀ v, ∃ w ∈ D, G.Adj v w

/-- The total domination number `γₜ(G)`: the least size of a total dominating set
(`0` if there is none, i.e. if `G` has an isolated vertex). -/
noncomputable def totalDominationNumber : ℕ :=
  sInf {n | ∃ D : Finset V, D.card = n ∧ IsTotalDominating G D}

lemma totalDominationNumber_le {D : Finset V} (hD : IsTotalDominating G D) :
    totalDominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, rfl, hD⟩

/-- Leaves (pendant vertices): vertices of degree one. -/
def leaves : Finset V := Finset.univ.filter fun v => G.degree v = 1

/-- Support vertices: vertices adjacent to a leaf. -/
def supportVertices : Finset V :=
  Finset.univ.filter fun v => ∃ w, G.Adj v w ∧ G.degree w = 1

/-- `isolatesIn G X` is the number of isolated vertices of the induced subgraph `⟨X⟩`. -/
def isolatesIn (X : Finset V) : ℕ := (X.filter fun v => ∀ w ∈ X, ¬ G.Adj v w).card

/-- The number of connected components of the induced subgraph `⟨X⟩`. -/
noncomputable def numComponents (X : Set V) : ℕ := Nat.card (G.induce X).ConnectedComponent

/-- The eccentricity of a vertex set `S`: the largest distance from a vertex to `S`. -/
noncomputable def eccSet (S : Set V) : ℕ∞ := ⨆ v, ⨅ c ∈ S, G.edist v c

/-! ### Tools for lower bounds on the number of components -/

/-- A labelling that is constant along edges of `⟨X⟩` is constant on its components. -/
lemma label_eq_of_reachable {X : Set V} {ι : Type*} (lab : V → ι)
    (hlab : ∀ v w, v ∈ X → w ∈ X → G.Adj v w → lab v = lab w)
    {a b : X} (h : (G.induce X).Reachable a b) : lab a = lab b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj p ih =>
    rename_i u v w
    rw [← ih]
    exact hlab u v u.2 v.2 (by simpa using hadj)

/-- If `k` vertices of `X` get pairwise distinct labels from a labelling that is
constant along the edges of `⟨X⟩`, then `⟨X⟩` has at least `k` components. -/
lemma le_numComponents {X : Set V} {ι : Type*} (lab : V → ι)
    (hlab : ∀ v w, v ∈ X → w ∈ X → G.Adj v w → lab v = lab w)
    {k : ℕ} (r : Fin k → V) (hr : ∀ i, r i ∈ X) (hinj : Function.Injective (lab ∘ r)) :
    k ≤ numComponents G X := by
  classical
  unfold numComponents
  let c : Fin k → (G.induce X).ConnectedComponent :=
    fun i => (G.induce X).connectedComponentMk ⟨r i, hr i⟩
  have hc : Function.Injective c := by
    intro i j hij
    apply hinj
    have := ConnectedComponent.exact hij
    exact label_eq_of_reachable G lab hlab this
  simpa using Nat.card_le_card_of_injective c hc

end S1Proofs
