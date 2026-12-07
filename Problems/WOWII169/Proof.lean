import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Written on the Wall II, Conjecture 169 (true)

**Conjecture 169 (Graffiti.pc).** If `G` is a simple connected graph, then
`Ls(G) ≥ 1 + max_v de(v) - min_v de(v)`, where `Ls(G)` is the largest number of
leaves of a spanning tree of `G` and `de(v)` is the number of vertices at even
distance from `v` (including `v` itself).

We prove it for every connected graph on at least two vertices. (On one vertex,
the only spanning tree has no leaves while the right side is `1`, so the
statement needs `n ≥ 2`, which is the implicit convention of the list.)

**Proof idea.** Fix a root `r` and a breadth-first spanning tree `T` with
parent map `par`. Every tree edge joins a vertex at even distance from `r` to
one at odd distance. Each non-leaf at even distance has a child (at odd distance)
that is not one fixed child `c₀` of `r`, and distinct vertices have distinct
children, so `#nonleaves(even) ≤ #odd - 1`, giving `leaves(T) ≥ 1 + #even - #odd`.
Symmetrically (odd non-leaves have children at even distance, never the root)
`leaves(T) ≥ 1 + #odd - #even`. With `#even = de(r)`, `#odd = n - de(r)`, rooting
at a maximiser `u` and a minimiser `w` of `de` and averaging gives the claim.
-/

namespace S1Proofs.WOWII169

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Number of vertices at even distance from `v` (including `v`). -/
noncomputable def de (v : V) : ℕ := (univ.filter fun w => Even (G.dist v w)).card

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

/-- The even / odd distance classes from `r`. -/
noncomputable def evenSet : Finset V := univ.filter fun v => Even (G.dist r v)
noncomputable def oddSet : Finset V := univ.filter fun v => ¬ Even (G.dist r v)

lemma card_even_add_odd : (evenSet (G := G) r).card + (oddSet (G := G) r).card = Fintype.card V :=
  card_filter_add_card_filter_not _

/-- A child of the root. -/
lemma exists_root_child [Nontrivial V] : ∃ c, c ≠ r ∧ par hG r c = r := by
  obtain ⟨x, hx⟩ := (bfs hG r).degree_pos_iff_exists_adj r |>.1 (degree_pos hG r r)
  exact ⟨x, child_of_adj hG r hx (fun h => absurd rfl h)⟩

/-- `leaves ≥ 1 + #even - #odd`. -/
lemma leaves_ge_even [Nontrivial V] :
    (evenSet (G := G) r).card + 1 ≤ leafCount (bfs hG r) + (oddSet (G := G) r).card := by
  obtain ⟨c₀, hc₀r, hc₀⟩ := exists_root_child hG r
  set E := evenSet (G := G) r
  set O := oddSet (G := G) r
  set NL := E.filter fun a => (bfs hG r).degree a ≠ 1
  -- the leaves at even distance
  have hsplit : E.card ≤ NL.card + leafCount (bfs hG r) := by
    refine (card_le_card ?_).trans (card_union_le NL _)
    intro a ha
    by_cases hd : (bfs hG r).degree a = 1
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hd⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨ha, hd⟩)
  -- each even non-leaf has a child other than `c₀`
  have hch : ∀ a ∈ NL, ∃ x, x ≠ r ∧ par hG r x = a ∧ x ≠ c₀ := by
    intro a ha
    simp only [NL, mem_filter] at ha
    by_cases har : a = r
    · obtain ⟨x, hx, hxc⟩ := exists_adj_ne hG r (z := c₀) ha.2
      obtain ⟨h1, h2⟩ := child_of_adj hG r hx (fun h => absurd har h)
      exact ⟨x, h1, h2, hxc⟩
    · obtain ⟨x, hx, hxp⟩ := exists_adj_ne hG r (z := par hG r a) ha.2
      obtain ⟨h1, h2⟩ := child_of_adj hG r hx (fun _ => hxp)
      refine ⟨x, h1, h2, ?_⟩
      rintro rfl; exact har (h2 ▸ hc₀)
  choose! f hf using hch
  have hinj : NL.card ≤ (O.erase c₀).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := hf a ha
      have haE := (mem_filter.1 (mem_filter.1 ha).1).2
      refine mem_erase.2 ⟨h3, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      have := bfs_parity hG r (a := f a) (b := a) (Or.inl ⟨h1, h2⟩)
      tauto
    · intro a ha b hb hab
      have := (hf a ha).2.1; rw [hab, (hf b hb).2.1] at this; exact this.symm
  have hc₀O : c₀ ∈ O := by
    have := bfs_parity hG r (a := c₀) (b := r) (Or.inl ⟨hc₀r, hc₀⟩)
    simp only [O, oddSet, mem_filter, mem_univ, true_and, dist_self] at this ⊢
    simpa using this
  rw [card_erase_of_mem hc₀O] at hinj
  have hO : 0 < O.card := card_pos.2 ⟨c₀, hc₀O⟩
  omega

/-- `leaves ≥ 1 + #odd - #even`. -/
lemma leaves_ge_odd [Nontrivial V] :
    (oddSet (G := G) r).card + 1 ≤ leafCount (bfs hG r) + (evenSet (G := G) r).card := by
  set E := evenSet (G := G) r
  set O := oddSet (G := G) r
  set NL := O.filter fun a => (bfs hG r).degree a ≠ 1
  have hsplit : O.card ≤ NL.card + leafCount (bfs hG r) := by
    refine (card_le_card ?_).trans (card_union_le NL _)
    intro a ha
    by_cases hd : (bfs hG r).degree a = 1
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hd⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨ha, hd⟩)
  have hch : ∀ a ∈ NL, ∃ x, x ≠ r ∧ par hG r x = a := by
    intro a ha
    simp only [NL, O, oddSet, mem_filter, mem_univ, true_and] at ha
    have har : a ≠ r := by rintro rfl; simp at ha
    obtain ⟨x, hx, hxp⟩ := exists_adj_ne hG r (z := par hG r a) ha.2
    exact ⟨x, child_of_adj hG r hx (fun _ => hxp)⟩
  choose! f hf using hch
  have hinj : NL.card ≤ (E.erase r).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨h1, h2⟩ := hf a ha
      have haO := (mem_filter.1 (mem_filter.1 ha).1).2
      refine mem_erase.2 ⟨h1, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      have := bfs_parity hG r (a := f a) (b := a) (Or.inl ⟨h1, h2⟩)
      tauto
    · intro a ha b hb hab
      have := (hf a ha).2; rw [hab, (hf b hb).2] at this; exact this.symm
  have hrE : r ∈ E := by simp [E, evenSet]
  rw [card_erase_of_mem hrE] at hinj
  have hE : 0 < E.card := card_pos.2 ⟨r, hrE⟩
  omega

omit hG in
/-- **WOWII Conjecture 169**, in the form `1 + de(u) ≤ Ls(G) + de(w)` for all `u, w`. -/
theorem conjecture169 [Nontrivial V] (hG : G.Connected) (u w : V) :
    1 + de G u ≤ Ls G + de G w := by
  have hu := leaves_ge_even (hG := hG) (r := u)
  have hw := leaves_ge_odd (hG := hG) (r := w)
  have hu' := le_Ls G (bfs_le (hG := hG) (r := u)) (bfs_isTree (hG := hG) (r := u))
  have hw' := le_Ls G (bfs_le (hG := hG) (r := w)) (bfs_isTree (hG := hG) (r := w))
  have cu := card_even_add_odd (hG := hG) (r := u)
  have cw := card_even_add_odd (hG := hG) (r := w)
  have du : de G u = (evenSet (G := G) u).card := rfl
  have dw : de G w = (evenSet (G := G) w).card := rfl
  omega

omit hG in
/-- **WOWII Conjecture 169**, as stated: `Ls(G) ≥ 1 + max_v de(v) - min_v de(v)`. -/
theorem conjecture169' [Nontrivial V] (hG : G.Connected) :
    (1 : ℤ) + (univ.sup (de G) : ℕ) - (univ.inf' univ_nonempty (de G) : ℕ) ≤ Ls G := by
  obtain ⟨u, -, hu⟩ := exists_mem_eq_sup univ univ_nonempty (de G)
  obtain ⟨w, -, hw⟩ := exists_mem_eq_inf' univ_nonempty (de G)
  have := conjecture169 hG u w
  rw [hu, hw]
  omega

end S1Proofs.WOWII169
