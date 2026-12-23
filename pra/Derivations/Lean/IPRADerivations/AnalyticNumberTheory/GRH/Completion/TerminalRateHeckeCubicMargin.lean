import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget
import IPRADerivations.Foundations.CubicQuotientBounds

/-! # Cost of raising the cubic Hecke allowance

The exact denominator identity gives a lower estimate for the floor
of the original cubic allowance. The extra mesh error and both integer
roundings together cost at most 9/32 of the squared binary length
allowance after weighting by the two ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.CubicQuotient (upper gap weighted_gap)
open QuarticTaylorBudgets (strictBinaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cubic_margin (D T f m x b R k L Z B ℓ : PTm n)
    (hB : Γ ⊢[PRAAx] le (num 72) B) (hD : Γ ⊢[PRAAx] le one D)
    (_hT : Γ ⊢[PRAAx] le one T) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one k) (hz : Γ ⊢[PRAAx] le one Z)
    (hx : Γ ⊢[PRAAx] le x (m*m)) (rank : Γ ⊢[PRAAx] le R (two*k))
    (pad : Γ ⊢[PRAAx] le (num 384*k) (arch T f m b))
    (cap : Γ ⊢[PRAAx] le (B*L+Z) (strictBinaryLength b*(B*Z)))
    (scale : Γ ⊢[PRAAx] D*f*(x*b)*(L*L*L) ≐ ℓ*(Z*Z*Z)) :
    let β := budget D T m k ℓ
    let γ := upper (T*f*x*b) L Z B m k
    let W := arch T f m b
    Γ ⊢[PRAAx] le (num 32*(R+num 4*k)*γ) (num 32*(R+num 4*k)*β+num 9*W) := by
  intro β γ W
  let d := strictBinaryLength b
  have hb := le_trans (Common.one_le_succ (num 71)) hB
  have den := Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hm) hk
  have floor : Γ ⊢[PRAAx] le (T*ℓ) (D*m*k*succ β) :=
    le_of_lt (Division.lt_mul_succ_quo (x := T*ℓ) (Common.pos_of_one_le den))
  have low : Γ ⊢[PRAAx] le (T*f*x*b*(L*L*L)) (m*k*(Z*Z*Z)*succ β) := by
    apply Common.mul_cancel_le hD
    ipra_le 𝔞 (Z*Z*Z)*sl floor with -𝔞 T*natEq scale
  have room : Γ ⊢[PRAAx] le (T*f*x*b*d*d) (m*W) := by
    ipra_le [W,arch,d] 𝔞 (T*f*b*d*d)*sl hx
  refine weighted_gap k B W (R+num 4*k) β γ hk hb ?_ ?_
    (gap (T*f*x*b) L Z B m k d W β hz hb hm hk cap room low)
  · ipra_le 12*sl rank + 𝔞 k*sl hB
  · ipra_le [W] 64*sl rank + sl pad

#print axioms cubic_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
