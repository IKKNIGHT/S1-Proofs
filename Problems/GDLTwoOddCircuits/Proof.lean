import Mathlib

/-!
# Graceful difference labelings of two odd circuits

Hertz and Picouleau (arXiv:1908.11300) call a labeling `f` of the vertices of a digraph `G` on
`n` vertices a *graceful difference labeling* (gdl) if `f` is a bijection onto `{1, …, n}` and
the arc labels `f(v) - f(u)` (for arcs `u → v`) are pairwise distinct. They conjecture that every
disjoint union of directed circuits has a gdl except `C₃` and `C₂ + C₃`, and they reduce the
conjecture to unions containing at least two odd circuits.

**Theorem (independent re-proof; first proved in Lean by EmircanEsen on lefttosolve, `reductions/arxiv-1908.11300.R1.lean`).** For all odd `a, b ≥ 3`, the union `C_a + C_b` has a gdl.

Circuit `C_m` has vertices `0, …, m-1` and arcs `p → (p+1) % m`. A gdl of `C_a + C_b` is a pair of
labelings `α` (of `C_a`) and `β` (of `C_b`) with values in `[1, a+b]`, jointly injective (hence
jointly a bijection onto `{1, …, a+b}`), whose `a + b` arc differences are pairwise distinct.

Constructions (`zig` lists a sorted set as min, max, 2nd min, 2nd max, …):
* `b ≡ 1 (mod 4)`: with `x = 2⌊(a+1)/4⌋`, `C_a` gets `zig({1..x} ∪ {top a-x labels})` and
  `C_b` gets the remaining block `{x+1, …, x+b}` in reversed `zig` order.
* `a ≡ b ≡ 3 (mod 4)`, `(a,b) ≠ (3,3)`: with `x = (a-3)/2`, start from the same shape and swap the
  second-smallest high label `b+x+2` for `x+3`.
* `a ≡ 1 (mod 4)` follows by symmetry, and `C₃ + C₃` is checked directly.
Every inequality is linear arithmetic once the case splits are made, so each step is `omega`.
-/

namespace S1Proofs.GDL

/-- Arc difference of circuit `C_m` with labeling `f` at arc `p → (p+1) % m`. -/
def dif (m : ℕ) (f : ℕ → ℤ) (p : ℕ) : ℤ := f ((p + 1) % m) - f p

/-- `α, β` form a graceful difference labeling of `C_a + C_b`. -/
def IsGDL2 (a b : ℕ) (α β : ℕ → ℤ) : Prop :=
  (∀ p < a, 1 ≤ α p ∧ α p ≤ a + b) ∧ (∀ p < b, 1 ≤ β p ∧ β p ≤ a + b) ∧
  (∀ p < a, ∀ q < a, α p = α q → p = q) ∧ (∀ p < b, ∀ q < b, β p = β q → p = q) ∧
  (∀ p < a, ∀ q < b, α p ≠ β q) ∧
  (∀ p < a, ∀ q < a, dif a α p = dif a α q → p = q) ∧
  (∀ p < b, ∀ q < b, dif b β p = dif b β q → p = q) ∧
  (∀ p < a, ∀ q < b, dif a α p ≠ dif b β q)

lemma IsGDL2.symm {a b : ℕ} {α β : ℕ → ℤ} (h : IsGDL2 a b α β) : IsGDL2 b a β α := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_, h4, h3, fun p hp q hq e => h5 q hq p hp e.symm, h7, h6,
    fun p hp q hq e => h8 q hq p hp e.symm⟩
  · have := h2 p hp; omega
  · have := h1 p hp; omega

/-- position `p` of the zig-zag order of a sorted `m`-element list ↦ index into the list -/
def zigIdx (m p : ℕ) : ℕ := if p % 2 = 0 then p / 2 else m - 1 - p / 2
/-- `(p + 1) % m` for `p < m` -/
def nxt (m p : ℕ) : ℕ := if p + 1 < m then p + 1 else 0
/-- `(m - p) % m` for `p < m` (reverses the circuit) -/
def rev (m p : ℕ) : ℕ := if p = 0 then 0 else m - p

lemma mod_eq_nxt {m p : ℕ} (hp : p < m) : (p + 1) % m = nxt m p := by
  unfold nxt; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : p + 1 = m := by omega
    rw [this, Nat.mod_self]

lemma dif_eq {m : ℕ} {f : ℕ → ℤ} {p : ℕ} (hp : p < m) : dif m f p = f (nxt m p) - f p := by
  rw [dif, mod_eq_nxt hp]

/-! ## Construction 1: `b ≡ 1 (mod 4)`, with `x = 2⌊(a+1)/4⌋` (so `2x = a ± 1`, `x` even) -/

def sA (x b i : ℕ) : ℕ := if i < x then i + 1 else b + i + 1
def tB (x i : ℕ) : ℕ := x + 1 + i
def α₁ (a x b p : ℕ) : ℤ := sA x b (zigIdx a p)
def β₁ (x b p : ℕ) : ℤ := tB x (zigIdx b (rev b p))

section C1
variable (a b x : ℕ) (ha : a % 2 = 1) (ha3 : 3 ≤ a) (hb : b % 4 = 1) (hb5 : 5 ≤ b)
  (hx : 2 * x = a - 1 ∨ 2 * x = a + 1) (hxe : x % 2 = 0) (hxa : 2 * x = a - 1 → a % 4 = 1)
  (hxa' : 2 * x = a + 1 → a % 4 = 3)
include ha ha3 hb hb5 hx hxe hxa hxa'

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

lemma c1_rangeA : ∀ p < a, 1 ≤ α₁ a x b p ∧ α₁ a x b p ≤ a + b := by
  intro p hp; simp only [α₁, sA, zigIdx]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c1_rangeB : ∀ p < b, 1 ≤ β₁ x b p ∧ β₁ x b p ≤ a + b := by
  intro p hp; simp only [β₁, tB, zigIdx, rev]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c1_injA : ∀ p < a, ∀ q < a, α₁ a x b p = α₁ a x b q → p = q := by
  intro p hp q hq; simp only [α₁, sA, zigIdx]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c1_injB : ∀ p < b, ∀ q < b, β₁ x b p = β₁ x b q → p = q := by
  intro p hp q hq; simp only [β₁, tB, zigIdx, rev]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c1_injAB : ∀ p < a, ∀ q < b, α₁ a x b p ≠ β₁ x b q := by
  intro p hp q hq; simp only [α₁, β₁, sA, tB, zigIdx, rev]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c1_difA : ∀ p < a, ∀ q < a, dif a (α₁ a x b) p = dif a (α₁ a x b) q → p = q := by
  intro p hp q hq
  rw [dif_eq hp, dif_eq hq]; simp only [α₁, sA, zigIdx, nxt]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c1_difB : ∀ p < b, ∀ q < b, dif b (β₁ x b) p = dif b (β₁ x b) q → p = q := by
  intro p hp q hq
  rw [dif_eq hp, dif_eq hq]; simp only [β₁, tB, zigIdx, nxt, rev]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c1_difAB : ∀ p < a, ∀ q < b, dif a (α₁ a x b) p ≠ dif b (β₁ x b) q := by
  intro p hp q hq
  rw [dif_eq hp, dif_eq hq]; simp only [α₁, β₁, sA, tB, zigIdx, nxt, rev]
  split_ifs <;> first | contradiction | (push_cast; omega)

theorem c1 : IsGDL2 a b (α₁ a x b) (β₁ x b) :=
  ⟨c1_rangeA a b x ha ha3 hb hb5 hx hxe hxa hxa', c1_rangeB a b x ha ha3 hb hb5 hx hxe hxa hxa',
    c1_injA a b x ha ha3 hb hb5 hx hxe hxa hxa', c1_injB a b x ha ha3 hb hb5 hx hxe hxa hxa',
    c1_injAB a b x ha ha3 hb hb5 hx hxe hxa hxa', c1_difA a b x ha ha3 hb hb5 hx hxe hxa hxa',
    c1_difB a b x ha ha3 hb hb5 hx hxe hxa hxa', c1_difAB a b x ha ha3 hb hb5 hx hxe hxa hxa'⟩

end C1


/-! ## Construction 2: `a ≡ b ≡ 3 (mod 4)`, `(a, b) ≠ (3, 3)`, with `x = (a-3)/2` (even) -/

def sA2 (x b i : ℕ) : ℕ :=
  if i < x then i + 1 else if i = x then x + 3 else if i = x + 1 then b + x + 1 else b + i + 1
def tB2 (x b i : ℕ) : ℕ :=
  if i = 0 then x + 1 else if i = 1 then x + 2 else if i + 2 ≤ b then x + i + 2 else x + b + 2
def α₂ (a x b p : ℕ) : ℤ := sA2 x b (zigIdx a p)
def β₂ (x b p : ℕ) : ℤ := tB2 x b (zigIdx b p)

section C2
variable (a b x : ℕ) (ha : a % 4 = 3) (hb : b % 4 = 3) (hab : 7 ≤ a + b) (hx : 2 * x + 3 = a)
include ha hb hab hx

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

lemma c2_rangeA : ∀ p < a, 1 ≤ α₂ a x b p ∧ α₂ a x b p ≤ a + b := by
  intro p hp; simp only [α₂, sA2, zigIdx]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c2_rangeB : ∀ p < b, 1 ≤ β₂ x b p ∧ β₂ x b p ≤ a + b := by
  intro p hp; simp only [β₂, tB2, zigIdx]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c2_injA : ∀ p < a, ∀ q < a, α₂ a x b p = α₂ a x b q → p = q := by
  intro p hp q hq; simp only [α₂, sA2, zigIdx]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c2_injB : ∀ p < b, ∀ q < b, β₂ x b p = β₂ x b q → p = q := by
  intro p hp q hq; simp only [β₂, tB2, zigIdx]; split_ifs <;> first | contradiction | (push_cast; omega)
lemma c2_injAB : ∀ p < a, ∀ q < b, α₂ a x b p ≠ β₂ x b q := by
  intro p hp q hq; simp only [α₂, β₂, sA2, tB2, zigIdx]; split_ifs <;> first | contradiction | (push_cast; omega)
/-- closed form of the arc differences of `C_a` under `α₂` -/
def gA2 (a b x p : ℕ) : ℤ :=
  if p + 1 < 2 * x then (if p % 2 = 0 then (a : ℤ) + b - 1 - p else -((a : ℤ) + b - 1 - p))
  else if p + 1 = 2 * x then -((b : ℤ) + 1) else if p = 2 * x then b
  else if p = 2 * x + 1 then -2 else if x = 0 then -((b : ℤ) - 2) else -((b : ℤ) + x)
/-- closed form of the arc differences of `C_b` under `β₂` -/
def gB2 (b p : ℕ) : ℤ :=
  if p = 0 then b + 1 else if p = 1 then -(b : ℤ)
  else if p + 1 = b then (if b = 3 then -1 else -(((b + 1) / 2 : ℕ) : ℤ))
  else if p = 2 then (b : ℤ) - 2 else if p % 2 = 0 then (b : ℤ) - 1 - p else -((b : ℤ) - 1 - p)

lemma c2_dA : ∀ p < a, dif a (α₂ a x b) p = gA2 a b x p := by
  intro p hp; rw [dif_eq hp]; unfold gA2
  split_ifs <;> simp only [α₂, sA2, zigIdx, nxt] <;> split_ifs <;> first | contradiction | (push_cast; omega)
lemma c2_dB : ∀ p < b, dif b (β₂ x b) p = gB2 b p := by
  intro p hp; rw [dif_eq hp]; unfold gB2
  split_ifs <;> simp only [β₂, tB2, zigIdx, nxt] <;> split_ifs <;> first | contradiction | (push_cast; omega)
lemma c2_difA : ∀ p < a, ∀ q < a, dif a (α₂ a x b) p = dif a (α₂ a x b) q → p = q := by
  intro p hp q hq
  rw [c2_dA a b x ha hb hab hx p hp, c2_dA a b x ha hb hab hx q hq]; unfold gA2
  split_ifs <;> first | contradiction | (push_cast <;> omega) | (intro h; exact h.elim)
lemma c2_difB : ∀ p < b, ∀ q < b, dif b (β₂ x b) p = dif b (β₂ x b) q → p = q := by
  intro p hp q hq
  rw [c2_dB a b x ha hb hab hx p hp, c2_dB a b x ha hb hab hx q hq]; unfold gB2
  split_ifs <;> first | contradiction | (push_cast <;> omega) | (intro h; exact h.elim)
lemma c2_difAB : ∀ p < a, ∀ q < b, dif a (α₂ a x b) p ≠ dif b (β₂ x b) q := by
  intro p hp q hq
  rw [c2_dA a b x ha hb hab hx p hp, c2_dB a b x ha hb hab hx q hq]; unfold gA2 gB2
  split_ifs <;> first | contradiction | (push_cast <;> omega) | (intro h; exact h.elim)

theorem c2 : IsGDL2 a b (α₂ a x b) (β₂ x b) :=
  ⟨c2_rangeA a b x ha hb hab hx, c2_rangeB a b x ha hb hab hx, c2_injA a b x ha hb hab hx,
    c2_injB a b x ha hb hab hx, c2_injAB a b x ha hb hab hx, c2_difA a b x ha hb hab hx,
    c2_difB a b x ha hb hab hx, c2_difAB a b x ha hb hab hx⟩

end C2

/-! ## `C₃ + C₃` -/

def α₀ (p : ℕ) : ℤ := [3, 6, 5].getD p 0
def β₀ (p : ℕ) : ℤ := [1, 2, 4].getD p 0

theorem c0 : IsGDL2 3 3 α₀ β₀ := by
  unfold IsGDL2 dif α₀ β₀; decide

/-! ## Main theorem -/

/-- **Every disjoint union of two odd circuits `C_a + C_b` (`a, b ≥ 3` odd) has a graceful
difference labeling.** -/
theorem two_odd_circuits_have_gdl (a b : ℕ) (ha : a % 2 = 1) (hb : b % 2 = 1) (ha3 : 3 ≤ a)
    (hb3 : 3 ≤ b) : ∃ α β : ℕ → ℤ, IsGDL2 a b α β := by
  by_cases h1 : b % 4 = 1
  · exact ⟨_, _, c1 a b (2 * ((a + 1) / 4)) ha ha3 h1 (by omega) (by omega) (by omega) (by omega)
      (by omega)⟩
  by_cases h2 : a % 4 = 1
  · exact ⟨_, _, (c1 b a (2 * ((b + 1) / 4)) hb hb3 h2 (by omega) (by omega) (by omega) (by omega)
      (by omega)).symm⟩
  by_cases h3 : a = 3 ∧ b = 3
  · obtain ⟨rfl, rfl⟩ := h3; exact ⟨_, _, c0⟩
  · exact ⟨_, _, c2 a b ((a - 3) / 2) (by omega) (by omega) (by omega) (by omega)⟩

end S1Proofs.GDL
