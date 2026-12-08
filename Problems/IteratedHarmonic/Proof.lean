import Problems.IteratedHarmonic.Interval

/-!
# Iterated harmonic numbers: non-integrality for `n ≤ 5000` (partial result)

Conjecture (Ash–Ash–Ash–Plaza, arXiv:2303.02832): for `j ≥ 2` and `n ≥ 2`,
`h_j(n) = ∑_{k=1}^n 1/(k h₁(k) ⋯ h_{j-1}(k))` is never an integer.

Proved here with no `sorry`: `h_j(n)` is not an integer for every `j ≥ 2` and `2 ≤ n ≤ 5000`.

The proof uses: `h_j(n) > 1` for `n ≥ 2`; `h_{j+1}(n) ≤ h_j(n)`; `h_j(n)` increasing in `n`; and certified
rational enclosures (`Interval.lean`) showing
* `h₂(11) < 2 < h₂(12)`, `h₂(2196) < 3 < h₂(2197)`, `h₂(5000) < 4`;
* `h₃(768) < 2 < h₃(769)`, `h₃(5000) < 3`;
* `h₄(5000) < 2`.
So each value lies strictly between two consecutive integers.
This is only a finite range; see the README for the p-adic reduction of the general `j = 2` case.
-/

namespace S1Proofs.IteratedHarmonic

lemma not_int_of_between' {x : ℚ} {m : ℤ} (h1 : (m : ℚ) < x) (h2 : x < m + 1) :
    ¬ ∃ z : ℤ, x = z := by
  rintro ⟨z, rfl⟩
  have a : m < z := by exact_mod_cast h1
  have b : z < m + 1 := by exact_mod_cast h2
  omega

theorem cert_facts :
    (iv 11).2.2.2.1 < 2 * Dn ∧ 2 * Dn < (iv 12).2.2.1 ∧
    (iv 2196).2.2.2.1 < 3 * Dn ∧ 3 * Dn < (iv 2197).2.2.1 ∧ (iv 5000).2.2.2.1 < 4 * Dn ∧
    (iv 768).2.2.2.2.2.1 < 2 * Dn ∧ 2 * Dn < (iv 769).2.2.2.2.1 ∧
    (iv 5000).2.2.2.2.2.1 < 3 * Dn ∧ (iv 5000).2.2.2.2.2.2 < 2 * Dn := by
  unfold iv; decide +kernel

lemma qD : (0 : ℚ) < (Dn : ℚ) := by norm_num [Dn]

lemma lt_of_num_lt {u : ℕ} {c : ℕ} {y : ℚ} (hy : y ≤ (u : ℚ) / Dn) (h : u < c * Dn) : y < c := by
  refine lt_of_le_of_lt hy ?_
  rw [div_lt_iff₀ qD]; exact_mod_cast h

lemma gt_of_num_gt {l : ℕ} {c : ℕ} {y : ℚ} (hy : (l : ℚ) / Dn ≤ y) (h : c * Dn < l) : (c : ℚ) < y := by
  refine lt_of_lt_of_le ?_ hy
  rw [lt_div_iff₀ qD]; exact_mod_cast h

theorem h2_not_int (n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 5000) : ¬ ∃ z : ℤ, h 2 n = z := by
  obtain ⟨f1, f2, f3, f4, f5, -, -, -, -⟩ := cert_facts
  by_cases a : n ≤ 11
  · have := lt_of_num_lt (iv_correct 11 (by norm_num)).a4 f1
    exact not_int_of_between' (m := 1) (by simpa using h_gt_one 2 hn2)
      (by push_cast at this ⊢; linarith [h_mono_n 2 a])
  by_cases b : n ≤ 2196
  · have lo := gt_of_num_gt (iv_correct 12 (by norm_num)).a3 f2
    have hi := lt_of_num_lt (iv_correct 2196 (by norm_num)).a4 f3
    exact not_int_of_between' (m := 2) (by push_cast at lo ⊢; linarith [h_mono_n 2 (show 12 ≤ n by omega)])
      (by push_cast at hi ⊢; linarith [h_mono_n 2 b])
  · have lo := gt_of_num_gt (iv_correct 2197 (by norm_num)).a3 f4
    have hi := lt_of_num_lt (iv_correct 5000 le_rfl).a4 f5
    exact not_int_of_between' (m := 3) (by push_cast at lo ⊢; linarith [h_mono_n 2 (show 2197 ≤ n by omega)])
      (by push_cast at hi ⊢; linarith [h_mono_n 2 hn])

theorem h3_not_int (n : ℕ) (hn2 : 2 ≤ n) (hn : n ≤ 5000) : ¬ ∃ z : ℤ, h 3 n = z := by
  obtain ⟨-, -, -, -, -, f6, f7, f8, -⟩ := cert_facts
  by_cases a : n ≤ 768
  · have := lt_of_num_lt (iv_correct 768 (by norm_num)).a6 f6
    exact not_int_of_between' (m := 1) (by simpa using h_gt_one 3 hn2)
      (by push_cast at this ⊢; linarith [h_mono_n 3 a])
  · have lo := gt_of_num_gt (iv_correct 769 (by norm_num)).a5 f7
    have hi := lt_of_num_lt (iv_correct 5000 le_rfl).a6 f8
    exact not_int_of_between' (m := 2) (by push_cast at lo ⊢; linarith [h_mono_n 3 (show 769 ≤ n by omega)])
      (by push_cast at hi ⊢; linarith [h_mono_n 3 hn])

theorem hj_not_int_of_four_le (j n : ℕ) (hj : 4 ≤ j) (hn2 : 2 ≤ n) (hn : n ≤ 5000) :
    ¬ ∃ z : ℤ, h j n = z := by
  obtain ⟨-, -, -, -, -, -, -, -, f9⟩ := cert_facts
  have := lt_of_num_lt (iv_correct 5000 le_rfl).a7 f9
  exact not_int_of_between' (m := 1) (by simpa using h_gt_one j hn2)
    (by push_cast at this ⊢; linarith [h_le_of_le (by norm_num) hj n, h_mono_n 4 hn])

/-- **Main theorem.** For every `j ≥ 2` and `2 ≤ n ≤ 5000`, `h_j(n)` is not an integer. -/
theorem iterated_harmonic_not_int (j n : ℕ) (hj : 2 ≤ j) (hn2 : 2 ≤ n) (hn : n ≤ 5000) :
    ¬ ∃ z : ℤ, h j n = z := by
  rcases (show j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | h4
  · exact h2_not_int n hn2 hn
  · exact h3_not_int n hn2 hn
  · exact hj_not_int_of_four_le j n h4 hn2 hn

end S1Proofs.IteratedHarmonic
