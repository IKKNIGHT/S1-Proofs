import Mathlib

/-!
# Iterated harmonic numbers: definitions and basic monotonicity

Ash, Ash, Ash and Plaza (arXiv:2303.02832) define
`h₁(n) = ∑_{k=1}^n 1/k` and, for `j ≥ 2`,
`h_j(n) = ∑_{k=1}^n 1 / (k · h₁(k) · h₂(k) ⋯ h_{j-1}(k))`,
and conjecture that `h_j(n)` is never an integer for `j ≥ 2`, `n ≥ 2`.

Here `W j k = k · h₁(k) ⋯ h_j(k)`, so `h j n = ∑_{k=1}^n 1 / W (j-1) k`.
-/

namespace S1Proofs.IteratedHarmonic
open Finset

/-- `W j k = k * h₁(k) * ⋯ * h_j(k)`; in particular `W 0 k = k`. -/
def W : ℕ → ℕ → ℚ
  | 0, k => k
  | j + 1, k => W j k * ∑ i ∈ Icc 1 k, 1 / W j i

/-- The `j`-th iterated harmonic number `h_j(n)` (meaningful for `j ≥ 1`). -/
def h (j n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, 1 / W (j - 1) k

lemma W_succ (j k : ℕ) : W (j + 1) k = W j k * h (j + 1) k := by
  simp [W, h]

lemma W_pos : ∀ j k, 1 ≤ k → 0 < W j k
  | 0, k, hk => by
      simp only [W]; exact_mod_cast hk
  | j + 1, k, hk => by
      rw [W]
      refine mul_pos (W_pos j k hk) (Finset.sum_pos ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩)
      intro i hi
      exact one_div_pos.mpr (W_pos j i (Finset.mem_Icc.mp hi).1)

lemma W_one : ∀ j, W j 1 = 1
  | 0 => by simp [W]
  | j + 1 => by simp [W, W_one j]

lemma h_term_nonneg (j : ℕ) {k : ℕ} (hk : k ∈ Icc 1 n) : 0 ≤ 1 / W (j - 1) k :=
  le_of_lt (one_div_pos.mpr (W_pos _ _ (Finset.mem_Icc.mp hk).1))

lemma h_ge_one (j : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ h j n := by
  have h1 : (1 : ℕ) ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have := Finset.single_le_sum (f := fun k => 1 / W (j - 1) k)
    (fun k hk => h_term_nonneg (n := n) j hk) h1
  simpa [h, W_one] using this

lemma h_gt_one (j : ℕ) {n : ℕ} (hn : 2 ≤ n) : 1 < h j n := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Icc 1 n := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => 1 / W (j - 1) k) hsub
    (fun k hk _ => h_term_nonneg (n := n) j hk)
  have h2 : 0 < 1 / W (j - 1) 2 := one_div_pos.mpr (W_pos _ _ (by norm_num))
  have : ∑ k ∈ ({1, 2} : Finset ℕ), 1 / W (j - 1) k = 1 + 1 / W (j - 1) 2 := by
    rw [Finset.sum_pair (by norm_num), W_one]; simp
  unfold h; linarith

/-- `h_{j+2}(n) ≤ h_{j+1}(n)`: each term shrinks by the factor `h_{j+1}(k) ≥ 1`. -/
lemma h_succ_le (j n : ℕ) : h (j + 2) n ≤ h (j + 1) n := by
  unfold h
  apply Finset.sum_le_sum
  intro k hk
  have hk1 := (Finset.mem_Icc.mp hk).1
  simp only [Nat.add_sub_cancel]
  rw [show j + 2 - 1 = j + 1 by omega, W_succ]
  have hW := W_pos j k hk1
  have hh := h_ge_one (j + 1) hk1
  apply one_div_le_one_div_of_le hW
  nlinarith

lemma h_le_of_le {m j : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) (n : ℕ) : h j n ≤ h m n := by
  induction j, hmj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hmj ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (h_succ_le i n).trans ih

lemma not_int_of_between {x : ℚ} (h1 : 1 < x) (h2 : x < 2) : ¬ ∃ z : ℤ, x = z := by
  rintro ⟨z, rfl⟩
  have a : (1 : ℤ) < z := by exact_mod_cast h1
  have b : z < 2 := by exact_mod_cast h2
  omega

lemma h_mono_n (j : ℕ) {m n : ℕ} (hmn : m ≤ n) : h j m ≤ h j n := by
  unfold h
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
  intro k hk _; exact h_term_nonneg (n := n) j hk

lemma h_succ_n (j n : ℕ) : h j (n + 1) = h j n + 1 / W (j - 1) (n + 1) := by
  unfold h; rw [Finset.sum_Icc_succ_top (by omega)]

lemma W_zero_eq (k : ℕ) : W 0 k = k := rfl
lemma W_one_eq (k : ℕ) : W 1 k = k * h 1 k := by rw [W_succ]; rfl
lemma W_two_eq (k : ℕ) : W 2 k = k * h 1 k * h 2 k := by rw [W_succ, W_one_eq]

end S1Proofs.IteratedHarmonic
