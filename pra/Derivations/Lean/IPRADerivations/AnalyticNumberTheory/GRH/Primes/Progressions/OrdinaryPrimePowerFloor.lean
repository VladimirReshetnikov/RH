import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerPeak

/-! Rational certificate for excluding small ordinates at the peak.
E/Z bounds the relative error in the pole-cleared sum divided by s.
The analytic estimate on this error is a hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem small_error (D x y E Z : PTm n)
    (hx : Γ ⊢[PRAAx] lt D (two*x)) (hy : Γ ⊢[PRAAx] le (num 16*y) D)
    (hz : Γ ⊢[PRAAx] le one Z)
    (err : Γ ⊢[PRAAx] le (num 27*num 27*x*x*E*E)
      (num 26*num 26*(ad D x*ad D x+y*y)*Z*Z)) :
    Γ ⊢[PRAAx] le (num 40*E) (num 39*Z) := by
  have h := low_height _ _ _ (le_of_lt hx) hy
  have pos : Γ ⊢[PRAAx] le one x := by
    ipra_cases (lt_or_le zero x) as [yes,no] with [hx]
    · exact yes
    · ipra_le sl hx+sl no+𝔞 D
  have sq : Γ ⊢[PRAAx] le (num 40*E*(num 40*E)) (num 39*Z*(num 39*Z)) := by
    apply Common.mul_cancel_le (Common.one_le_mul _ _
      (show Γ ⊢[PRAAx] le one (num 64*num 27*num 27) by ipra_le!)
      (Common.one_le_mul _ _ pos pos))
    ipra_le 1600*(64*sl err+676*𝔞 Z*𝔞 Z*sl h)+659776*𝔞 x*𝔞 x*𝔞 Z*𝔞 Z
  ipra_cases (lt_or_le (num 39*Z) (num 40*E)) as [bad,ok] with [sq,hz]
  · refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl sq+(40*𝔞 E+39*𝔞 Z)*sl bad+40*𝔞 E+38*𝔞 Z+sl hz
  · exact ok

theorem sample_floor (D x y E Z W B : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] lt D (two*x))
    (hy : Γ ⊢[PRAAx] le (num 16*y) D) (hz : Γ ⊢[PRAAx] le one Z)
    (err : Γ ⊢[PRAAx] le (num 27*num 27*x*x*E*E)
      (num 26*num 26*(ad D x*ad D x+y*y)*Z*Z))
    (rev : Γ ⊢[PRAAx] le (x*B*Z) (x*B*E+D*Z*W)) :
    Γ ⊢[PRAAx] le B (num 80*W) := by
  have e := small_error D x y E Z hx hy hz err
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hd hz)
  ipra_le 80*sl rev+2*𝔞 x*𝔞 B*sl e+𝔞 Z*𝔞 B*(sl hx+1)

#print axioms small_error
#print axioms sample_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
