import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.NetThreshold

/-! # Separate estimates for the price of a weighted selector

The budget keeps the signed adjustment together with the saving.
The multiplier R is needed only on the last term. The remaining
bounds can be checked with R = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p L μ A B Z T V c U R H X : PTm n} {W : ZT n}

/-- If the cost after savings is at most eight units, the other three
contributions take at most eight, three and three times R units.
This yields the sufficient test 11 H ≤ X. -/
theorem net_price_of_bounds
    (stride : Γ ⊢[PRAAx] le μ two)
    (positive : Γ ⊢[PRAAx] le one R)
    (level : Γ ⊢[PRAAx] le (num 11*H) X)
    (cost : Γ ⊢[PRAAx] zle
      (ZT.ofNat (p*L*two)*(ZT.ofNat c - W)) (ZT.ofNat (num 8*U+p*L*μ*A)))
    (offset : Γ ⊢[PRAAx] le (p*L*(B+Z)) (num 4*U))
    (column : Γ ⊢[PRAAx] le (L*T) U)
    (surcharge : Γ ⊢[PRAAx] le V (U*R)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat H*netPrice p L μ A B Z T V c W)
      (ZT.ofNat (two*U*X*R)) := by
  have fees := Common.mul_le_mul stride offset
  ipra_zle [netPrice]
    𝔞 H*(zsl cost + sl fees + 3*(sl column + sl surcharge) + 19*𝔞 U*sl positive)
      + 2*𝔞 (U*R)*sl level

/-- For stride two the adjusted cost can be estimated by first
bounding a repeated weight and then cancelling its credited part. -/
theorem cost_of_credit {J E : PTm n}
    (adjust : Γ ⊢[PRAAx] zle (ZT.ofNat (p*L)*(ZT.ofNat c - W)) (ZT.ofNat (J+E)))
    (weight : Γ ⊢[PRAAx] le J (two*U+p*L*A))
    (rest : Γ ⊢[PRAAx] le E (two*U)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (p*L*two)*(ZT.ofNat c - W))
      (ZT.ofNat (num 8*U+p*L*two*A)) := by
  ipra_zle 2*(zsl adjust + sl weight + sl rest)

#print axioms net_price_of_bounds
#print axioms cost_of_credit

end LeanProofs.IPRA.Analysis.GradedExponential
