import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Comparing a number with a square using binary logarithms

Rounding the two logarithms costs at most two units. In the reverse
direction, a bound on the signed difference of the floors gives
multiplicative bounds for the original natural numbers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedDyadicTransfer

/-- Twice the lower-cutoff floor subtracted from the upper-cutoff floor. -/
def dyadicDifference (X Y : ℕ) : ℤ := (Nat.log 2 X : ℤ) - 2*(Nat.log 2 Y : ℤ)

private theorem floor_bounds (A : ℕ) (hA : 0 < A) :
    (Nat.log 2 A : ℝ) ≤ Real.logb 2 A ∧ Real.logb 2 A < (Nat.log 2 A : ℝ)+1 := by
  rw [← Real.natFloor_logb_natCast 2 A]
  exact ⟨Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)), Nat.lt_floor_add_one _⟩

/-- Taking the two binary floors adds at most two to the absolute error. -/
theorem abs_dyadic_le (X Y : ℕ) (hX : 0 < X) (hY : 0 < Y) :
    |(dyadicDifference X Y : ℝ)| ≤ |(Real.log X - 2*Real.log Y)/Real.log 2|+2 := by
  obtain ⟨hx₁,hx₂⟩ := floor_bounds X hX
  obtain ⟨hy₁,hy₂⟩ := floor_bounds Y hY
  unfold dyadicDifference
  push_cast
  rw [sub_div, mul_div_assoc, ← Real.logb, ← Real.logb]
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.logb 2 X - 2*Real.logb 2 Y),
    neg_le_abs (Real.logb 2 X - 2*Real.logb 2 Y)]

/-- Convert a dyadic difference bound to two inequalities between natural numbers. -/
theorem raw_of_floors (X Y B : ℕ) (hX : 0 < X) (hY : 0 < Y)
    (h : |(dyadicDifference X Y : ℝ)| ≤ B) :
    2*X ≤ Y^2*2^(B+2) ∧ Y^2 ≤ X*2^(B+2) := by
  let a := Nat.log 2 X
  let b := Nat.log 2 Y
  unfold dyadicDifference at h
  push_cast at h
  obtain ⟨lo, hi⟩ := abs_le.mp h
  have hab : a ≤ 2*b+B := by
    exact_mod_cast (show (Nat.log 2 X : ℝ) ≤ 2*Nat.log 2 Y+B by linarith only [hi])
  have hba : 2*b ≤ a+B := by
    exact_mod_cast (show (2 : ℝ)*Nat.log 2 Y ≤ Nat.log 2 X+B by linarith only [lo])
  have ax := Nat.pow_log_le_self 2 hX.ne'
  have by' := Nat.pow_log_le_self 2 hY.ne'
  have xA := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) X
  have yB := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) Y
  constructor
  · calc
      2*X ≤ 2*2^(a+1) := Nat.mul_le_mul_left _ xA.le
      _ = 2^(a+2) := by rw [pow_succ 2 (a+1), Nat.mul_comm]
      _ ≤ 2^(2*b+B+2) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hab _)
      _ = (2^b)^2*2^(B+2) := by rw [Nat.add_assoc, pow_add, Nat.mul_comm 2 b, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left by' _)
  · calc
      Y^2 ≤ (2^(b+1))^2 := Nat.pow_le_pow_left yB.le _
      _ = 2^(2*b+2) := by rw [← pow_mul]; congr 1; omega
      _ ≤ 2^(a+B+2) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hba _)
      _ = 2^a*2^(B+2) := by rw [Nat.add_assoc, pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ ax

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedDyadicTransfer
