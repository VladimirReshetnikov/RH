import IPRADerivations.Combinatorics.WeightedTests.SpreadFourthSum

/-! # Transfer a fourth moment across a cleared weight estimate

The factor U² in the weight costs one power of t after taking fourth
powers. Only the intermediate clearing factor Z needs to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {Z A Y R U B t H C j P b a m : PTm n}

theorem transfer_fourth (hz : Γ ⊢[PRAAx] le one Z)
    (weight : Γ ⊢[PRAAx] le (Z * A) (Y * (R * (U * U)) * B))
    (loss : Γ ⊢[PRAAx] le (pw U (num 8)) t)
    (moment : Γ ⊢[PRAAx] le (pw (H * B) (num 4)) (pw (C * Z) (num 4) * pw t (j + one)))
    (cap : Γ ⊢[PRAAx] le (R * C) P) :
    Γ ⊢[PRAAx] le (pw (H * A) (num 4)) (scale t j P Y) := by
  apply Common.mul_cancel_le (pw_one_le hz (num 4))
  unfold scale
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (pw_le_pw (num 4) (mul_le_mul_left H weight))) ?_
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_left (pw (Y * R) (num 4)) (Common.mul_le_mul loss moment))) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (pw (Z * Y) (num 4) * pw t (j + two)) (pw_le_pw (num 4) cap))

theorem eighth_power_le (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (num 8 * a) m) :
    Γ ⊢[PRAAx] le (pw (pw b a) (num 8)) (pw b m) :=
  le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp hb ha)

theorem transfer_fourth_power (hz : Γ ⊢[PRAAx] le one Z)
    (weight : Γ ⊢[PRAAx] le (Z * A) (Y * (R * (pw b a * pw b a)) * B))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (num 8 * a) m)
    (moment : Γ ⊢[PRAAx] le (pw (H * B) (num 4)) (pw (C * Z) (num 4) * pw (pw b m) (j + one)))
    (cap : Γ ⊢[PRAAx] le (R * C) P) :
    Γ ⊢[PRAAx] le (pw (H * A) (num 4)) (scale (pw b m) j P Y) :=
  transfer_fourth hz weight (eighth_power_le hb ha) moment cap

#print axioms transfer_fourth
#print axioms transfer_fourth_power

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
