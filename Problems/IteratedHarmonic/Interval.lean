import Problems.IteratedHarmonic.Defs
import Problems.IteratedHarmonic.IntervalCert

/-! Rigorous rational enclosures of `h₁, h₂, h₃` and an upper bound for `h₄` at every `k ≤ 5000`,
all with the common denominator `D = 2^40`, checked step by step against a certificate
(`IntervalCert.lean`, produced by `gen_certs.py` with outward rounding). -/

namespace S1Proofs.IteratedHarmonic
open Finset

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def Dn : ℕ := 2 ^ 40

/-- One certificate step from index `k` (row `r`) to `k+1` (row `r'`).
Row = (LH, UH, L2, U2, L3, U3, U4). -/
def stepOK (k : ℕ) (r r' : Row) : Bool :=
  let (LH, UH, L2, U2, L3, U3, U4) := r
  let (LH', UH', L2', U2', L3', U3', U4') := r'
  0 < LH' && 0 < UH' && 0 < L2' && 0 < U2' && 0 < L3' &&
  LH' * (k + 1) ≤ LH * (k + 1) + Dn &&
  UH * (k + 1) + Dn ≤ UH' * (k + 1) &&
  L2' * ((k + 1) * UH') ≤ L2 * ((k + 1) * UH') + Dn * Dn &&
  U2 * ((k + 1) * LH') + Dn * Dn ≤ U2' * ((k + 1) * LH') &&
  L3' * ((k + 1) * UH' * U2') ≤ L3 * ((k + 1) * UH' * U2') + Dn * Dn * Dn &&
  U3 * ((k + 1) * LH' * L2') + Dn * Dn * Dn ≤ U3' * ((k + 1) * LH' * L2') &&
  U4 * ((k + 1) * LH' * L2' * L3') + Dn * Dn * Dn * Dn ≤ U4' * ((k + 1) * LH' * L2' * L3')

def chain : ℕ → List Row → Bool
  | k, r :: r' :: rest => stepOK k r r' && chain (k + 1) (r' :: rest)
  | _, _ => true

lemma chain_get : ∀ (l : List Row) (k : ℕ), chain k l = true →
    ∀ i, i + 1 < l.length → stepOK (k + i) (l.getD i default) (l.getD (i + 1) default) = true
  | [], _, _, i, hi => by simp at hi
  | [_], _, _, i, hi => by simp at hi
  | r :: r' :: rest, k, hc, i, hi => by
    simp only [chain, Bool.and_eq_true] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := chain_get (r' :: rest) (k + 1) hc.2 i (by simp at hi ⊢; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem chain_ok : chain 0 intervalList = true := by decide +kernel

theorem intervalList_length : intervalList.length = 5001 := by decide +kernel

@[irreducible] def iv (k : ℕ) : Row := intervalList.getD k default

theorem ivStep_ok (k : ℕ) (hk : k < 5000) : stepOK k (iv k) (iv (k + 1)) = true := by
  have := chain_get intervalList 0 chain_ok k (by rw [intervalList_length]; omega)
  unfold iv; simpa using this

theorem iv_zero : iv 0 = (0, 0, 0, 0, 0, 0, 0) := by unfold iv; decide +kernel

/-- `L' / D ≤ L / D + E / (c D)` from the integer step `L' c ≤ L c + E`. -/
lemma lo_step {D c L L' E : ℚ} (hD : 0 < D) (hc : 0 < c) (hs : L' * c ≤ L * c + E) :
    L' / D ≤ L / D + E / (c * D) := by
  rw [div_add_div _ _ hD.ne' (mul_pos hc hD).ne', div_le_div_iff₀ hD (mul_pos hD (mul_pos hc hD))]
  nlinarith [mul_le_mul_of_nonneg_left hs (le_of_lt (mul_pos hD hD))]

/-- `U / D + E / (c D) ≤ U' / D` from the integer step `U c + E ≤ U' c`. -/
lemma up_step {D c U U' E : ℚ} (hD : 0 < D) (hc : 0 < c) (hs : U * c + E ≤ U' * c) :
    U / D + E / (c * D) ≤ U' / D := by
  rw [div_add_div _ _ hD.ne' (mul_pos hc hD).ne', div_le_div_iff₀ (mul_pos hD (mul_pos hc hD)) hD]
  nlinarith [mul_le_mul_of_nonneg_left hs (le_of_lt (mul_pos hD hD))]

structure Encl (k : ℕ) : Prop where
  a1 : ((iv k).1 : ℚ) / Dn ≤ h 1 k
  a2 : h 1 k ≤ ((iv k).2.1 : ℚ) / Dn
  a3 : ((iv k).2.2.1 : ℚ) / Dn ≤ h 2 k
  a4 : h 2 k ≤ ((iv k).2.2.2.1 : ℚ) / Dn
  a5 : ((iv k).2.2.2.2.1 : ℚ) / Dn ≤ h 3 k
  a6 : h 3 k ≤ ((iv k).2.2.2.2.2.1 : ℚ) / Dn
  a7 : h 4 k ≤ ((iv k).2.2.2.2.2.2 : ℚ) / Dn

lemma W_three_eq (k : ℕ) : W 3 k = k * h 1 k * h 2 k * h 3 k := by rw [W_succ, W_two_eq]

theorem iv_correct : ∀ k ≤ 5000, Encl k := by
  have qD : (0 : ℚ) < (Dn : ℚ) := by norm_num [Dn]
  intro k hk
  induction k with
  | zero => exact ⟨by simp [iv_zero, h], by simp [iv_zero, h], by simp [iv_zero, h],
      by simp [iv_zero, h], by simp [iv_zero, h], by simp [iv_zero, h], by simp [iv_zero, h]⟩
  | succ k ih =>
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (by omega)
    have hs := ivStep_ok k (by omega)
    rcases hr : iv k with ⟨LH, UH, L2, U2, L3, U3, U4⟩
    rcases hr' : iv (k + 1) with ⟨LH', UH', L2', U2', L3', U3', U4'⟩
    rw [hr] at i1 i2 i3 i4 i5 i6 i7
    rw [hr, hr'] at hs
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hs
    obtain ⟨hLH, hUH, hL2, hU2, hL3, s1, s2, s3, s4, s5, s6, s7⟩ := hs
    simp only at i1 i2 i3 i4 i5 i6 i7
    have qk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have qLH : (0 : ℚ) < LH' := by exact_mod_cast hLH
    have qUH : (0 : ℚ) < UH' := by exact_mod_cast hUH
    have qL2 : (0 : ℚ) < L2' := by exact_mod_cast hL2
    have qU2 : (0 : ℚ) < U2' := by exact_mod_cast hU2
    have qL3 : (0 : ℚ) < L3' := by exact_mod_cast hL3
    have t1 : (LH' : ℚ) * (k + 1) ≤ LH * (k + 1) + Dn := by exact_mod_cast s1
    have t2 : (UH : ℚ) * (k + 1) + Dn ≤ UH' * (k + 1) := by exact_mod_cast s2
    have t3 : (L2' : ℚ) * ((k + 1) * UH') ≤ L2 * ((k + 1) * UH') + Dn * Dn := by exact_mod_cast s3
    have t4 : (U2 : ℚ) * ((k + 1) * LH') + Dn * Dn ≤ U2' * ((k + 1) * LH') := by exact_mod_cast s4
    have t5 : (L3' : ℚ) * ((k + 1) * UH' * U2') ≤ L3 * ((k + 1) * UH' * U2') + Dn * Dn * Dn := by
      exact_mod_cast s5
    have t6 : (U3 : ℚ) * ((k + 1) * LH' * L2') + Dn * Dn * Dn ≤ U3' * ((k + 1) * LH' * L2') := by
      exact_mod_cast s6
    have t7 : (U4 : ℚ) * ((k + 1) * LH' * L2' * L3') + Dn * Dn * Dn * Dn ≤
        U4' * ((k + 1) * LH' * L2' * L3') := by exact_mod_cast s7
    -- recurrences
    have e1 : h 1 (k + 1) = h 1 k + 1 / ((k : ℚ) + 1) := by
      rw [h_succ_n, Nat.sub_self, W_zero_eq]; push_cast; ring
    have e2 : h 2 (k + 1) = h 2 k + 1 / (((k : ℚ) + 1) * h 1 (k + 1)) := by
      rw [h_succ_n, show (2 - 1 : ℕ) = 1 from rfl, W_one_eq]; push_cast; ring
    have e3 : h 3 (k + 1) = h 3 k + 1 / (((k : ℚ) + 1) * h 1 (k + 1) * h 2 (k + 1)) := by
      rw [h_succ_n, show (3 - 1 : ℕ) = 2 from rfl, W_two_eq]; push_cast; ring
    have e4 : h 4 (k + 1) =
        h 4 k + 1 / (((k : ℚ) + 1) * h 1 (k + 1) * h 2 (k + 1) * h 3 (k + 1)) := by
      rw [h_succ_n, show (4 - 1 : ℕ) = 3 from rfl, W_three_eq]; push_cast; ring
    -- h₁
    have A1 : (LH' : ℚ) / Dn ≤ h 1 (k + 1) := by
      have := lo_step qD qk t1
      rw [e1]; rw [show (Dn : ℚ) / (((k : ℚ) + 1) * Dn) = 1 / ((k : ℚ) + 1) by field_simp] at this
      linarith
    have A2 : h 1 (k + 1) ≤ (UH' : ℚ) / Dn := by
      have := up_step qD qk t2
      rw [e1]; rw [show (Dn : ℚ) / (((k : ℚ) + 1) * Dn) = 1 / ((k : ℚ) + 1) by field_simp] at this
      linarith
    have p1 : 0 < h 1 (k + 1) := lt_of_lt_of_le (div_pos qLH qD) A1
    -- h₂
    have A3 : (L2' : ℚ) / Dn ≤ h 2 (k + 1) := by
      have := lo_step qD (mul_pos qk qUH) t3
      have b : (Dn : ℚ) * Dn / (((k : ℚ) + 1) * UH' * Dn) ≤ 1 / (((k : ℚ) + 1) * h 1 (k + 1)) := by
        rw [show (Dn : ℚ) * Dn / (((k : ℚ) + 1) * UH' * Dn) = 1 / (((k : ℚ) + 1) * (UH' / Dn)) by
          field_simp]
        exact one_div_le_one_div_of_le (mul_pos qk p1) (mul_le_mul_of_nonneg_left A2 qk.le)
      rw [e2]; linarith
    have A4 : h 2 (k + 1) ≤ (U2' : ℚ) / Dn := by
      have := up_step qD (mul_pos qk qLH) t4
      have b : 1 / (((k : ℚ) + 1) * h 1 (k + 1)) ≤ (Dn : ℚ) * Dn / (((k : ℚ) + 1) * LH' * Dn) := by
        rw [show (Dn : ℚ) * Dn / (((k : ℚ) + 1) * LH' * Dn) = 1 / (((k : ℚ) + 1) * (LH' / Dn)) by
          field_simp]
        exact one_div_le_one_div_of_le (mul_pos qk (div_pos qLH qD))
          (mul_le_mul_of_nonneg_left A1 qk.le)
      rw [e2]; linarith
    have p2 : 0 < h 2 (k + 1) := lt_of_lt_of_le (div_pos qL2 qD) A3
    -- h₃
    have A5 : (L3' : ℚ) / Dn ≤ h 3 (k + 1) := by
      have := lo_step qD (mul_pos (mul_pos qk qUH) qU2) t5
      have b : (Dn : ℚ) * Dn * Dn / (((k : ℚ) + 1) * UH' * U2' * Dn) ≤
          1 / (((k : ℚ) + 1) * h 1 (k + 1) * h 2 (k + 1)) := by
        rw [show (Dn : ℚ) * Dn * Dn / (((k : ℚ) + 1) * UH' * U2' * Dn) =
          1 / (((k : ℚ) + 1) * (UH' / Dn) * (U2' / Dn)) by field_simp]
        exact one_div_le_one_div_of_le (mul_pos (mul_pos qk p1) p2)
          (mul_le_mul (mul_le_mul_of_nonneg_left A2 qk.le) A4 p2.le (mul_pos qk (div_pos qUH qD)).le)
      rw [e3]; linarith
    have A6 : h 3 (k + 1) ≤ (U3' : ℚ) / Dn := by
      have := up_step qD (mul_pos (mul_pos qk qLH) qL2) t6
      have b : 1 / (((k : ℚ) + 1) * h 1 (k + 1) * h 2 (k + 1)) ≤
          (Dn : ℚ) * Dn * Dn / (((k : ℚ) + 1) * LH' * L2' * Dn) := by
        rw [show (Dn : ℚ) * Dn * Dn / (((k : ℚ) + 1) * LH' * L2' * Dn) =
          1 / (((k : ℚ) + 1) * (LH' / Dn) * (L2' / Dn)) by field_simp]
        exact one_div_le_one_div_of_le (mul_pos (mul_pos qk (div_pos qLH qD)) (div_pos qL2 qD))
          (mul_le_mul (mul_le_mul_of_nonneg_left A1 qk.le) A3 (div_pos qL2 qD).le (mul_pos qk p1).le)
      rw [e3]; linarith
    have p3 : 0 < h 3 (k + 1) := lt_of_lt_of_le (div_pos qL3 qD) A5
    -- h₄
    have A7 : h 4 (k + 1) ≤ (U4' : ℚ) / Dn := by
      have := up_step qD (mul_pos (mul_pos (mul_pos qk qLH) qL2) qL3) t7
      have b : 1 / (((k : ℚ) + 1) * h 1 (k + 1) * h 2 (k + 1) * h 3 (k + 1)) ≤
          (Dn : ℚ) * Dn * Dn * Dn / (((k : ℚ) + 1) * LH' * L2' * L3' * Dn) := by
        rw [show (Dn : ℚ) * Dn * Dn * Dn / (((k : ℚ) + 1) * LH' * L2' * L3' * Dn) =
          1 / (((k : ℚ) + 1) * (LH' / Dn) * (L2' / Dn) * (L3' / Dn)) by field_simp]
        exact one_div_le_one_div_of_le
          (mul_pos (mul_pos (mul_pos qk (div_pos qLH qD)) (div_pos qL2 qD)) (div_pos qL3 qD))
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left A1 qk.le) A3 (div_pos qL2 qD).le
            (mul_pos qk p1).le) A5 (div_pos qL3 qD).le (mul_pos (mul_pos qk p1) p2).le)
      rw [e4]; linarith
    constructor <;> simp only [hr'] <;> assumption

end S1Proofs.IteratedHarmonic
