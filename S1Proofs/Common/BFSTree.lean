import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Breadth-first spanning trees and the leaf number `Ls`

For a connected graph `G` and a root `r`, `bfs hG r` is a breadth-first spanning
tree: each vertex `u ≠ r` is joined to a parent `par hG r u` that is one step
closer to `r`. We prove it is a spanning tree of `G` and provide basic tools
for counting its leaves. `Ls G` is the maximum number of leaves of a spanning tree.
-/

namespace S1Proofs

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Number of leaves (degree-one vertices) of a graph. -/
noncomputable def leafCount (T : SimpleGraph V) : ℕ := (univ.filter fun v => T.degree v = 1).card

/-- The leaf number `Ls(G)`: the largest number of leaves of a spanning tree of `G`. -/
noncomputable def Ls : ℕ := sSup {k | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k}

lemma le_Ls {T : SimpleGraph V} (hT : T ≤ G) (ht : T.IsTree) : leafCount T ≤ Ls G := by
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨T', -, -, rfl⟩
    exact card_le_univ _
  · exact ⟨T, hT, ht, rfl⟩

variable {G} (hG : G.Connected) (r : V)
include hG

omit [Fintype V] in

lemma exists_parent {u : V} (hu : u ≠ r) : ∃ w, G.Adj u w ∧ G.dist r w + 1 = G.dist r u := by
  obtain ⟨p, hp⟩ := (hG u r).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hu
  | cons h q =>
    rename_i w
    refine ⟨w, h, le_antisymm ?_ ?_⟩
    · have h1 : G.dist w r ≤ q.length := dist_le q
      rw [Walk.length_cons] at hp
      rw [dist_comm, dist_comm (u := r)]
      omega
    · have := hG.dist_triangle (u := r) (v := w) (w := u)
      rw [(dist_eq_one_iff_adj).2 h.symm] at this
      exact this

/-- Parent of `u` in a BFS tree rooted at `r` (the root is its own parent). -/
noncomputable def par (u : V) : V :=
  if h : u = r then r else Classical.choose (exists_parent hG r h)

lemma par_spec {u : V} (hu : u ≠ r) :
    G.Adj u (par hG r u) ∧ G.dist r (par hG r u) + 1 = G.dist r u := by
  unfold par; simp only [hu, dite_false]; exact Classical.choose_spec (exists_parent hG r hu)

lemma par_ne {u : V} (hu : u ≠ r) : par hG r u ≠ u := fun h => by
  have := (par_spec hG r hu).1; rw [h] at this; exact G.irrefl this

/-- The BFS tree rooted at `r`: edges `{u, par u}` for `u ≠ r`. -/
noncomputable def bfs : SimpleGraph V where
  Adj a b := (a ≠ r ∧ par hG r a = b) ∨ (b ≠ r ∧ par hG r b = a)
  symm := ⟨fun a b h => h.symm⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨ha, h⟩ | ⟨ha, h⟩ <;> exact par_ne hG r ha h⟩

lemma bfs_adj {a b : V} : (bfs hG r).Adj a b ↔ (a ≠ r ∧ par hG r a = b) ∨ (b ≠ r ∧ par hG r b = a) :=
  Iff.rfl

lemma bfs_le : bfs hG r ≤ G := by
  intro a b h
  rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact (par_spec hG r ha).1
  · exact (par_spec hG r hb).1.symm

lemma bfs_dist {a b : V} (h : (bfs hG r).Adj a b) :
    G.dist r a + 1 = G.dist r b ∨ G.dist r b + 1 = G.dist r a := by
  rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact Or.inr (par_spec hG r ha).2
  · exact Or.inl (par_spec hG r hb).2

lemma bfs_parity {a b : V} (h : (bfs hG r).Adj a b) :
    (Even (G.dist r a) ↔ ¬ Even (G.dist r b)) := by
  rcases bfs_dist hG r h with h | h <;> rw [← h] <;> simp [Nat.even_add_one]

lemma bfs_reachable_root : ∀ n u, G.dist r u = n → (bfs hG r).Reachable u r := by
  intro n
  induction n with
  | zero =>
    intro u hu
    have : u = r := by
      by_contra hne
      have := (par_spec hG r hne).2; omega
    subst this; rfl
  | succ n ih =>
    intro u hu
    have hne : u ≠ r := by rintro rfl; simp at hu
    have := ih (par hG r u) (by have := (par_spec hG r hne).2; omega)
    exact (Adj.reachable (Or.inl ⟨hne, rfl⟩)).trans this

lemma bfs_connected [Nonempty V] : (bfs hG r).Connected :=
  ⟨fun u v => (bfs_reachable_root hG r _ u rfl).trans (bfs_reachable_root hG r _ v rfl).symm⟩

lemma bfs_edgeFinset : (bfs hG r).edgeFinset = (univ.erase r).image fun u => s(u, par hG r u) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, bfs_adj, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, Sym2.eq_swap⟩
    · rintro ⟨u, hu, he⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, rfl⟩
      · exact Or.inr ⟨hu, rfl⟩

lemma bfs_card_edges : (bfs hG r).edgeFinset.card + 1 = Fintype.card V := by
  rw [bfs_edgeFinset, card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ]
  · have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
    omega
  · intro u hu v hv he
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hu hv
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · have a := (par_spec hG r hu).2
      have b := (par_spec hG r hv).2
      rw [h2] at a; rw [← h1] at b; omega

lemma bfs_isTree [Nonempty V] : (bfs hG r).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨bfs_connected hG r, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  exact bfs_card_edges hG r

/-- In the BFS tree, a vertex adjacent to `a` other than its parent is a child of `a`. -/
lemma child_of_adj {a x : V} (h : (bfs hG r).Adj a x) (hx : a ≠ r → x ≠ par hG r a) :
    x ≠ r ∧ par hG r x = a := by
  rcases h with ⟨ha, rfl⟩ | h
  · exact absurd rfl (hx ha)
  · exact h

lemma degree_pos [Nontrivial V] (a : V) : 0 < (bfs hG r).degree a := by
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨p⟩ := (bfs_connected hG r).preconnected a b
  cases p with
  | nil => exact absurd rfl hb
  | cons h _ => exact (bfs hG r).degree_pos_iff_exists_adj a |>.2 ⟨_, h⟩

/-- If `a` has degree at least two, it has a neighbour other than any given vertex `z`. -/
lemma exists_adj_ne {a z : V} (h : (bfs hG r).degree a ≠ 1) [Nontrivial V] :
    ∃ x, (bfs hG r).Adj a x ∧ x ≠ z := by
  have h2 : 1 < ((bfs hG r).neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]; have := degree_pos hG r a; omega
  obtain ⟨x, hx, hxz⟩ := exists_mem_ne h2 z
  exact ⟨x, (mem_neighborFinset _ _ _).1 hx, hxz⟩

end S1Proofs
