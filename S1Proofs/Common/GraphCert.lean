import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Certificates for distances in concrete graphs

To compute graph distances in a concrete finite graph by `decide`, we use
*potential certificates*: a function `f : V → ℕ` with `f s = 0` that changes
by at most one along every edge and such that every vertex `v ≠ s` has a
neighbour with a smaller value. Then `f v` is exactly the distance from `s`
to `v` (this is what breadth-first search computes).
-/

namespace S1Proofs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A potential that is 1-Lipschitz along edges grows by at most the length of
a walk. -/
lemma le_add_length_of_walk (f : V → ℕ) (hlip : ∀ v w, G.Adj v w → f w ≤ f v + 1) :
    ∀ {u v : V} (p : G.Walk u v), f v ≤ f u + p.length := by
  intro u v p
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.length_cons]
    have := hlip _ _ h
    omega

/-- A descending potential yields walks to the source of the right length. -/
lemma exists_walk_of_descent (s : V) (f : V → ℕ) (h0 : f s = 0)
    (hdesc : ∀ v, v ≠ s → ∃ w, G.Adj v w ∧ f w + 1 = f v) :
    ∀ n v, f v = n → ∃ p : G.Walk v s, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    by_cases hvs : v = s
    · subst hvs; exact ⟨Walk.nil, rfl⟩
    · obtain ⟨w, -, hw⟩ := hdesc v hvs
      omega
  | succ n ih =>
    intro v hv
    have hvs : v ≠ s := by rintro rfl; omega
    obtain ⟨w, hadj, hw⟩ := hdesc v hvs
    obtain ⟨p, hp⟩ := ih w (by omega)
    exact ⟨Walk.cons hadj p, by simp [hp]⟩

/-- A BFS potential certificate computes `edist`. -/
theorem edist_eq_of_potential (s : V) (f : V → ℕ) (h0 : f s = 0)
    (hlip : ∀ v w, G.Adj v w → f w ≤ f v + 1)
    (hdesc : ∀ v, v ≠ s → ∃ w, G.Adj v w ∧ f w + 1 = f v) (v : V) :
    G.edist s v = f v := by
  obtain ⟨p, hp⟩ := exists_walk_of_descent s f h0 hdesc (f v) v rfl
  apply le_antisymm
  · rw [edist_comm]
    calc G.edist v s ≤ p.length := edist_le p
      _ = f v := by simp [hp]
  · have hr : G.Reachable s v := ⟨p.reverse⟩
    obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_edist
    rw [← hq]
    have := le_add_length_of_walk f hlip q
    exact_mod_cast (by omega : f v ≤ q.length)

/-- Distance matrices certified row by row. -/
structure DistCert (G : SimpleGraph V) (D : V → V → ℕ) : Prop where
  zero : ∀ s, D s s = 0
  lip : ∀ s v w, G.Adj v w → D s w ≤ D s v + 1
  desc : ∀ s v, v ≠ s → ∃ w, G.Adj v w ∧ D s w + 1 = D s v

theorem DistCert.edist_eq {D : V → V → ℕ} (h : DistCert G D) (s v : V) :
    G.edist s v = D s v :=
  edist_eq_of_potential s (D s) (h.zero s) (h.lip s) (h.desc s) v

theorem DistCert.reachable {D : V → V → ℕ} (h : DistCert G D) (s v : V) :
    G.Reachable s v := by
  apply reachable_of_edist_ne_top
  rw [h.edist_eq]
  exact ENat.coe_ne_top _

theorem DistCert.connected [Nonempty V] {D : V → V → ℕ} (h : DistCert G D) : G.Connected :=
  ⟨fun s v => h.reachable s v⟩

theorem DistCert.eccent_eq [Fintype V] [Nonempty V] {D : V → V → ℕ} (h : DistCert G D) (s : V) :
    G.eccent s = (Finset.univ.sup (D s) : ℕ) := by
  rw [eccent_def]
  apply le_antisymm
  · refine iSup_le fun v => ?_
    rw [h.edist_eq]
    exact_mod_cast Finset.le_sup (f := D s) (Finset.mem_univ v)
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (D s)
    rw [hv, ← h.edist_eq]
    exact le_iSup (fun v => G.edist s v) v

end S1Proofs

namespace S1Proofs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem DistCert.dist_eq {D : V → V → ℕ} (h : DistCert G D) (s v : V) :
    G.dist s v = D s v := by
  have := (h.reachable s v).coe_dist_eq_edist
  rw [h.edist_eq] at this
  exact_mod_cast this

end S1Proofs
