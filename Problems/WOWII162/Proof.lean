import S1Proofs.Common.BFSTree

/-!
# Written on the Wall II, Conjecture 162 (true)

**Conjecture 162 (Graffiti.pc).** If `G` is a simple connected graph, then
`Ls(G) ≥ freq(min_v l(v)) · ⌊1/δ(G)⌋`, where `Ls(G)` is the maximum number of
leaves of a spanning tree, `l(v)` is the independence number of the
neighbourhood of `v`, `freq(min l)` is the number of vertices attaining the
minimum of `l`, and `δ(G)` the minimum degree.

We prove it for every connected graph on at least two vertices.

**Proof.** If `δ ≥ 2` the right side is `0`. If `δ = 1`, a leaf has `l = 1` and
every vertex has `l ≥ 1`, so `freq(min l)` counts vertices `v` with `l(v) = 1`;
such a `v` is *simplicial* (its neighbourhood is a clique). Root a breadth-first
spanning tree at a non-simplicial vertex `r`. A simplicial vertex `w ≠ r` is never
a parent: if `par u = w`, then `u` and `par w` are both neighbours of `w`, hence
adjacent, so `u` would be one step closer to `r` than it is. So every simplicial
vertex is a leaf of the tree. If there is no non-simplicial vertex, `G` is
complete, and `δ = 1` forces `G = K₂`, where both vertices are leaves.
-/

namespace S1Proofs.WOWII162

open SimpleGraph Finset Classical S1Proofs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A set of vertices is independent. -/
def IsIndep (s : Finset V) : Prop := ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

/-- `l(v)`: the independence number of the subgraph induced by the neighbourhood of `v`. -/
noncomputable def l (v : V) : ℕ := ((G.neighborFinset v).powerset.filter (IsIndep G)).sup card

lemma le_l {v : V} {s : Finset V} (hs : s ⊆ G.neighborFinset v) (hi : IsIndep G s) :
    s.card ≤ l G v :=
  le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hs, hi⟩)

lemma l_le_degree (v : V) : l G v ≤ G.degree v := by
  refine Finset.sup_le fun s hs => ?_
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card (mem_powerset.1 (mem_filter.1 hs).1)

/-- A vertex is simplicial if its neighbourhood is a clique. -/
def Simplicial (v : V) : Prop := ∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b

lemma simplicial_of_l_le_one {v : V} (h : l G v ≤ 1) : Simplicial G v := by
  intro a b ha hb hab
  by_contra hn
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa [mem_neighborFinset]
  have hind : IsIndep G {a, b} := by
    intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact G.irrefl
    · exact hn
    · exact fun h => hn h.symm
    · exact G.irrefl
  have := le_l G hsub hind
  rw [card_pair hab] at this
  omega

variable {G} (hG : G.Connected) (r : V)
include hG

/-- A simplicial vertex other than the root is never a parent in a BFS tree. -/
lemma simplicial_not_parent {w u : V} (hw : Simplicial G w) (hwr : w ≠ r) (hur : u ≠ r)
    (hp : par hG r u = w) : False := by
  have h1 := par_spec hG r hur
  have h2 := par_spec hG r hwr
  rw [hp] at h1
  have hne : u ≠ par hG r w := by
    intro h; rw [← h] at h2; omega
  have hadj := hw u (par hG r w) h1.1.symm h2.1 hne
  have := hG.dist_triangle (u := r) (v := par hG r w) (w := u)
  rw [(dist_eq_one_iff_adj).2 hadj.symm] at this
  omega

/-- Simplicial vertices other than the root are leaves of the BFS tree. -/
lemma simplicial_leaf [Nontrivial V] {w : V} (hw : Simplicial G w) (hwr : w ≠ r) :
    (bfs hG r).degree w = 1 := by
  by_contra hd
  obtain ⟨x, hx, hxp⟩ := exists_adj_ne hG r (z := par hG r w) hd
  obtain ⟨h1, h2⟩ := child_of_adj hG r hx (fun _ => hxp)
  exact simplicial_not_parent hG r hw hwr h1 h2

/-- If every vertex is simplicial, the root is adjacent to every other vertex. -/
lemma adj_of_all_simplicial (hall : ∀ v, Simplicial G v) {v : V} (hv : v ≠ r) : G.Adj r v := by
  by_cases hp : par hG r v = r
  · have := (par_spec hG r hv).1; rw [hp] at this; exact this.symm
  · exact (simplicial_not_parent hG r (hall _) hp hv rfl).elim

omit hG in
/-- **WOWII Conjecture 162.** -/
theorem conjecture162 [Nontrivial V] (hG : G.Connected) :
    (univ.filter fun v => l G v = univ.inf' univ_nonempty (l G)).card * (1 / G.minDegree)
      ≤ Ls G := by
  by_cases hδ : G.minDegree = 1
  swap
  · have : 1 / G.minDegree = 0 := by
      rcases Nat.lt_or_ge G.minDegree 1 with h | h
      · rw [show G.minDegree = 0 by omega, Nat.div_zero]
      · exact Nat.div_eq_of_lt (by omega)
    rw [this, mul_zero]; exact Nat.zero_le _
  rw [hδ, Nat.div_self one_pos, mul_one]
  have hdeg : ∀ v, 0 < G.degree v := fun v => hG.preconnected.degree_pos_of_nontrivial v
  have hl1 : ∀ v, 1 ≤ l G v := by
    intro v
    obtain ⟨a, ha⟩ := (G.degree_pos_iff_exists_adj v).1 (hdeg v)
    have := le_l G (s := {a}) (v := v) (by simpa [mem_neighborFinset]) (by
      intro x hx y hy; simp only [mem_singleton] at hx hy; subst hx hy; exact G.irrefl)
    simpa using this
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  have hlx : l G x ≤ 1 := (l_le_degree G x).trans (by rw [← hx, hδ])
  have hmin : univ.inf' univ_nonempty (l G) = 1 :=
    le_antisymm ((inf'_le _ (mem_univ x)).trans hlx) (le_inf' _ _ fun v _ => hl1 v)
  rw [hmin]
  set F := univ.filter fun v => l G v = 1
  have hFS : ∀ v ∈ F, Simplicial G v := fun v hv =>
    simplicial_of_l_le_one G (mem_filter.1 hv).2.le
  by_cases hex : ∃ r, ¬ Simplicial G r
  · obtain ⟨r, hr⟩ := hex
    calc F.card ≤ leafCount (bfs hG r) := by
          refine card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, ?_⟩
          exact simplicial_leaf hG r (hFS v hv) (by rintro rfl; exact hr (hFS _ hv))
      _ ≤ Ls G := le_Ls G (bfs_le hG r) (bfs_isTree hG r)
  · push Not at hex
    -- `G` is complete, so `δ = n - 1 = 1` and `n = 2`.
    have hcomplete : ∀ u v, u ≠ v → G.Adj u v := fun u v huv =>
      adj_of_all_simplicial hG u hex huv.symm
    have hdx : G.degree x = Fintype.card V - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset x = univ.erase x := by
        ext y
        simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
        exact ⟨fun h => h.ne.symm, fun h => hcomplete x y (Ne.symm h)⟩
      rw [this, card_erase_of_mem (mem_univ _), card_univ]
    have hn : Fintype.card V = 2 := by
      have := Fintype.one_lt_card (α := V); omega
    obtain ⟨r⟩ : Nonempty V := inferInstance
    have hleaf : leafCount (bfs hG r) = Fintype.card V := by
      unfold leafCount
      rw [filter_true_of_mem, card_univ]
      intro v _
      have h1 := degree_pos hG r v
      have h2 := (bfs hG r).degree_lt_card_verts v
      omega
    calc F.card ≤ Fintype.card V := card_le_univ _
      _ = leafCount (bfs hG r) := hleaf.symm
      _ ≤ Ls G := le_Ls G (bfs_le hG r) (bfs_isTree hG r)

end S1Proofs.WOWII162
