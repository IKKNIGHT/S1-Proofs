import Problems.IteratedHarmonic.Defs

/-!
# Iterated harmonic numbers, `j = 2`: a `p`-adic reduction (general, conditional)

Let `h₂(n) = ∑_{k ≤ n} 1/(k H_k)`, where `H_k = h₁(k)` is the `k`-th harmonic number.

**Window lemma.** If `p` is prime and `v_p(h₂(p-1)) < 0`, then `h₂(n)` is not an integer for every
`n` with `p - 1 ≤ n ≤ 2p - 1`.

*Proof.* `H_{p-1}` is `p`-integral. For `p ≤ k < 2p`, `H_k = 1/p + (p-integral)`, so
`v_p(H_k) = -1` and `v_p(1/(k H_k)) = 1 - v_p(k) ≥ 0`. Hence `h₂(n) - h₂(p-1)` is `p`-integral, and
`h₂(n) = z ∈ ℤ` would make `h₂(p-1)` `p`-integral.

**Reduction.** Every `n ≥ 2` lies in such a window for some prime `p ≥ 3` (Bertrand's postulate, with
`p = 3` for `n = 2, 3`). So the conjecture for `j = 2` follows from
`(★) v_p(h₂(p-1)) < 0 for every prime p ≥ 3`.
We checked `(★)` numerically for all primes `p < 10⁶`, see `Attempts/Round2-searches`. It is
not proved for all `p`; it looks like a Wolstenholme-type statement.
-/

namespace S1Proofs.IteratedHarmonic
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

local notation "v" => padicValRat p

lemma nn_add {q r : ℚ} (hq : 0 ≤ v q) (hr : 0 ≤ v r) : 0 ≤ v (q + r) := by
  by_cases h0 : q + r = 0
  · simp [h0]
  · exact le_trans (le_min hq hr) (padicValRat.min_le_padicValRat_add h0)

lemma nn_sum (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 0 ≤ v (f i)) : 0 ≤ v (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact nn_add (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

lemma v_nat_of_not_dvd {k : ℕ} (hk : ¬ p ∣ k) : v (k : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hk]; simp

lemma v_inv_nat_of_not_dvd {k : ℕ} (hk : ¬ p ∣ k) : 0 ≤ v (1 / (k : ℚ)) := by
  rw [one_div, padicValRat.inv, v_nat_of_not_dvd hk, neg_zero]

lemma not_dvd_of_lt_two_mul {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * p) (hne : i ≠ p) : ¬ p ∣ i := by
  rintro ⟨c, rfl⟩
  rcases c with _ | _ | c
  · omega
  · exact hne (by ring)
  · nlinarith [hp.out.two_le]

/-- `v_p(H_k) = -1` for `p ≤ k < 2p`. -/
lemma v_H (k : ℕ) (hpk : p ≤ k) (hk : k < 2 * p) : v (h 1 k) = -1 := by
  have hmem : p ∈ Icc 1 k := Finset.mem_Icc.mpr ⟨hp.out.one_le, hpk⟩
  have hsplit : h 1 k = 1 / (p : ℚ) + ∑ i ∈ (Icc 1 k).erase p, 1 / (i : ℚ) := by
    unfold h; simp only [show 1 - 1 = 0 from rfl, W_zero_eq]
    exact (Finset.add_sum_erase _ (fun i : ℕ => 1 / (i : ℚ)) hmem).symm
  have hA : 0 ≤ v (∑ i ∈ (Icc 1 k).erase p, 1 / (i : ℚ)) := by
    refine nn_sum _ _ fun i hi => v_inv_nat_of_not_dvd ?_
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact not_dvd_of_lt_two_mul h1 (by omega) hne
  have hvp : v (1 / (p : ℚ)) = -1 := by
    rw [one_div, padicValRat.inv, padicValRat.self hp.out.one_lt]
  have hp0 : (1 / (p : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
    positivity
  rw [hsplit]
  by_cases hA0 : ∑ i ∈ (Icc 1 k).erase p, 1 / (i : ℚ) = 0
  · rw [hA0, add_zero, hvp]
  · have hpos : 0 < h 1 k := lt_of_lt_of_le one_pos (h_ge_one 1 (by have := hp.out.one_le; omega))
    rw [padicValRat.add_eq_of_lt (by rw [← hsplit]; exact hpos.ne') hp0 hA0 (by rw [hvp]; omega),
      hvp]

/-- The terms `1/(k H_k)` with `p ≤ k < 2p` are `p`-integral. -/
lemma v_term (k : ℕ) (hpk : p ≤ k) (hk : k < 2 * p) : 0 ≤ v (1 / W 1 k) := by
  have hk1 : 1 ≤ k := le_trans hp.out.one_le hpk
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hH0 : h 1 k ≠ 0 := (lt_of_lt_of_le one_pos (h_ge_one 1 hk1)).ne'
  rw [W_one_eq, one_div, padicValRat.inv, padicValRat.mul hk0 hH0, v_H k hpk hk]
  have : v (k : ℚ) ≤ 1 := by
    by_cases hkp : k = p
    · subst hkp; rw [padicValRat.self hp.out.one_lt]
    · rw [v_nat_of_not_dvd (not_dvd_of_lt_two_mul hk1 hk hkp)]; norm_num
  linarith

lemma v_window (d : ℕ) (hd : p - 1 + d ≤ 2 * p - 1) : 0 ≤ v (h 2 (p - 1 + d) - h 2 (p - 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : h 2 (p - 1 + (d + 1)) - h 2 (p - 1) =
        (h 2 (p - 1 + d) - h 2 (p - 1)) + 1 / W 1 (p - 1 + d + 1) := by
      rw [show p - 1 + (d + 1) = p - 1 + d + 1 by omega, h_succ_n]; ring
    rw [e]
    have := hp.out.two_le
    exact nn_add (ih (by omega)) (v_term _ (by omega) (by omega))

/-- **Window lemma.** If `v_p(h₂(p-1)) < 0`, then `h₂(n)` is not an integer for `p-1 ≤ n ≤ 2p-1`. -/
theorem h2_not_int_window (hv : v (h 2 (p - 1)) < 0) (n : ℕ) (h1 : p - 1 ≤ n) (h2 : n ≤ 2 * p - 1) :
    ¬ ∃ z : ℤ, h 2 n = z := by
  rintro ⟨z, hz⟩
  have hw := v_window (p := p) (n - (p - 1)) (by omega)
  rw [show p - 1 + (n - (p - 1)) = n by omega, hz] at hw
  have hzv : 0 ≤ v (z : ℚ) := by rw [padicValRat.of_int]; exact Int.natCast_nonneg _
  have := nn_add (p := p) hzv (show 0 ≤ v (-((z : ℚ) - h 2 (p - 1))) by rwa [padicValRat.neg])
  rw [show (z : ℚ) + -((z : ℚ) - h 2 (p - 1)) = h 2 (p - 1) by ring] at this
  omega

/-- **Reduction of the `j = 2` conjecture to `(★)`.** If `v_p(h₂(p-1)) < 0` for every prime
`p ≥ 3`, then `h₂(n)` is never an integer for `n ≥ 2`. -/
theorem h2_not_int_of_star
    (star : ∀ q : ℕ, q.Prime → 3 ≤ q → padicValRat q (h 2 (q - 1)) < 0) (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ z : ℤ, h 2 n = z := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  by_cases h2 : q = 2
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact h2_not_int_window (p := 3) (star 3 Nat.prime_three le_rfl) n (by omega) (by omega)
  · have : Fact q.Prime := ⟨hq⟩
    have h3 : 3 ≤ q := by have := hq.two_le; omega
    exact h2_not_int_window (p := q) (star q hq h3) n (by omega) (by omega)

end S1Proofs.IteratedHarmonic
