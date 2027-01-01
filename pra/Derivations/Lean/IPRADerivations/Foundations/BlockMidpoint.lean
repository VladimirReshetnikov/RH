import IPRADerivations.Core.Conjunction
import IPRADerivations.Core.Division
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.PredecessorBounds

/-! # Space on either side of a middle block boundary

For m ≥ 4, five times the number of complete blocks in the first
half is at least 2m, even when m is odd. The extra unit in each
block leaves room for deleting the final position. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Foundations.BlockMidpoint

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m d : PTm n}

theorem bounds (k r : PTm n) (hm : Γ ⊢[PRAAx] le (num 4) m)
    (hd : Γ ⊢[PRAAx] le (num 5*r+one) d) :
    let i := quo m two*d
    let H := k+i
    Γ ⊢[PRAAx] le (two*m*r) H ⋏ lt H (k+monus m one*d) ⋏
      le (H+two*(m*r)) (pred (k+m*d)) ⋏ lt i (pred (m*d)) := by
  dsimp only
  have q : Γ ⊢[PRAAx] le two (quo m two) :=
    Division.le_quo_of_mul_le (.eqRefl two) (le_trans (by ipra_le!) hm)
  have lo := Division.mul_quo_le (Γ := Γ) (x := m) (.eqRefl two)
  have hi := Division.lt_mul_succ_quo (Γ := Γ) (x := m) (.eqRefl two)
  have side : Γ ⊢[PRAAx] le (two*m) (num 5*quo m two) := by ipra_le! with [q,hi]
  have room : Γ ⊢[PRAAx] lt (two*m*r) (quo m two*d) := by
    ipra_le! with [q,mul_le_mul_right r side,mul_le_mul_left (quo m two) hd]
  have gap : Γ ⊢[PRAAx] le (quo m two+two) m := by ipra_le! with [q,lo]
  have rest := mul_le_mul_right d gap
  have cut := eq_add_of_le (le_trans (Common.one_le_succ (num 3)) hm)
  refine ipra_and [le_trans (le_of_lt room) (le_add_left _ _), ?_, Common.le_pred_of_lt ?_,
    Common.le_pred_of_lt ?_]
  · ipra_le! with [rest,congrMul cut (.eqRefl d),hd]
  · ipra_le! with [room,mul_le_mul_right d lo]
  · ipra_le! with [rest,hd]

#print axioms bounds

end LeanProofs.IPRA.Foundations.BlockMidpoint
