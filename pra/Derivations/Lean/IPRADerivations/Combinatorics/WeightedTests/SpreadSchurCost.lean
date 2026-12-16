import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurSpace

/-! # The fourth-power cost of multiplying a Schur estimate by a frame count -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R b k f B A U d D : PTm n}

theorem frame_cost (room : Γ ⊢[PRAAx] le (pw R (num 4)) (pw b (k*f)))
    (cost : Γ ⊢[PRAAx] le (pw (B*A) two*pw b (k*f)) (pw (U*d*D) two)) :
    Γ ⊢[PRAAx] le (pw (R*B*A) (num 4)*pw b (k*f)) (pw (U*d*D) (num 4)) := by
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _)
    (mul_le_mul_right (pw (B*A) (num 4)*pw b (k*f)) room)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw two cost)

#print axioms frame_cost

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
