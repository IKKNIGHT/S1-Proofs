import S1Proofs.Common.BFSTree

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

open SimpleGraph Finset Classical S1Proofs


variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Number of vertices at even distance from `v` (including `v`). -/
noncomputable def de (v : V) : ℕ := (univ.filter fun w => Even (G.dist v w)).card


variable {G} (hG : G.Connected) (r : V)
include hG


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
