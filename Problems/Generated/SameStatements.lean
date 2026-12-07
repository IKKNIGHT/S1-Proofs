import Problems.Generated.WOWII319
import Problems.Generated.WOWII358
import Problems.Generated.WOWII359
import Problems.Generated.WOWII358_radius
import Problems.Generated.WOWII359_radius
import Problems.WOWII319.Proof
import Problems.WOWII358_359.Proof

/-!
# The generated statements are the hand-written ones

Regression check for `scripts/cex2lean.py`: each generated `Conjecture` is the same
proposition as the statement written by hand in `Problems/WOWII319` and
`Problems/WOWII358_359`.
-/

namespace S1Proofs.Gen

example : WOWII358.Conjecture ↔ S1Proofs.WOWII358.Conjecture358 := Iff.rfl
example : WOWII359.Conjecture ↔ S1Proofs.WOWII358.Conjecture359 := Iff.rfl
example : WOWII358_radius.Conjecture ↔ S1Proofs.WOWII358.Conjecture358_radius := Iff.rfl
example : WOWII359_radius.Conjecture ↔ S1Proofs.WOWII358.Conjecture359_radius := Iff.rfl

/-- The 319 premise is stated over `ℝ` in the generated file and over `ℕ` by hand. -/
example : WOWII319.Conjecture ↔ S1Proofs.WOWII319.Conjecture319 := by
  unfold WOWII319.Conjecture S1Proofs.WOWII319.Conjecture319
  refine forall_congr' fun n => forall_congr' fun G => forall_congr' fun _ => ?_
  simp only [Nat.cast_inj]
  rfl

end S1Proofs.Gen
