import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerFloor

/-! From the partial-summation saving on `[1, 3/2]` (`∫ ≤ 1/β - 2/27 < 26/(27 β)`) and a
rational upper bound `|P_N(s)| ≤ W/B < 1/80`, prove the cleared-denominator lower bound
`|γ_⋆| > 1/16` (`D < 16 y`) feeding the phase-window count. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)
open OrdinaryGaussianRates

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem saving_margin (D x P Q : PTm n)
    (hx : Γ ⊢[PRAAx] lt D (two*x))
    (h : Γ ⊢[PRAAx] le (num 27*x*P+two*x*Q) (num 27*D*Q)) :
    Γ ⊢[PRAAx] le (num 27*x*P) (num 26*D*Q) := by
  ipra_le sl h + 𝔞 Q * sl hx + 𝔞 Q

theorem integral_saving_step (D x P S U Q : PTm n)
    (hx : Γ ⊢[PRAAx] lt D (two*x))
    (htot : Γ ⊢[PRAAx] le (x*U) (D*Q))
    (hsav : Γ ⊢[PRAAx] le (two*Q) (num 27*S))
    (hsplit : Γ ⊢[PRAAx] le (P+S) U) :
    Γ ⊢[PRAAx] le (num 27*x*P) (num 26*D*Q) :=
  saving_margin D x P Q hx (by ipra_le 27 * 𝔞 x * sl hsplit + 27 * sl htot + 𝔞 x * sl hsav)

theorem partial_error_of_integral (D x y E Z P Q : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one Q)
    (hsave : Γ ⊢[PRAAx] le (num 27*x*P) (num 26*D*Q))
    (hrem : Γ ⊢[PRAAx] le (D*Q*E*(D*Q*E)) ((ad D x*ad D x+y*y)*(P*Z)*(P*Z))) :
    Γ ⊢[PRAAx] le (num 27*num 27*x*x*E*E) (num 26*num 26*(ad D x*ad D x+y*y)*Z*Z) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _
    (Common.one_le_mul _ _ hd hq) (Common.one_le_mul _ _ hd hq))
  ipra_le 729 * 𝔞 x * 𝔞 x * sl hrem +
    (27 * 𝔞 x * 𝔞 P + 26 * 𝔞 D * 𝔞 Q) * (𝔞 (ad D x) * 𝔞 (ad D x) + 𝔞 y * 𝔞 y) * 𝔞 Z * 𝔞 Z * sl hsave

theorem ordinate_lower_bound (D x y E Z P Q W B : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] lt D (two*x)) (hz : Γ ⊢[PRAAx] le one Z)
    (hsave : Γ ⊢[PRAAx] le (num 27*x*P) (num 26*D*Q))
    (hrem : Γ ⊢[PRAAx] le (D*Q*E*(D*Q*E)) ((ad D x*ad D x+y*y)*(P*Z)*(P*Z)))
    (rev : Γ ⊢[PRAAx] le (x*B*Z) (x*B*E+D*Z*W))
    (hW : Γ ⊢[PRAAx] lt (num 80*W) B) :
    Γ ⊢[PRAAx] lt D (num 16*y) := by
  have err := partial_error_of_integral D x y E Z P Q hd hq hsave hrem
  ipra_cases (lt_or_le D (num 16*y)) as [ok,bad] with [hd,hx,hz,err,rev,hW]
  · exact ok
  · exact .botE _ (le_lt_absurd _ (sample_floor D x y E Z W B hd hx bad hz err rev) hW)

theorem ordinate_lower_bound_of_peak (T H D x y u v E Z P Q W B : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one Q) (hz : Γ ⊢[PRAAx] le one Z)
    (root : Γ ⊢[PRAAx] lt ((num 8*T+one)*D) (num 16*T*u))
    (hv : Γ ⊢[PRAAx] le v (H*D)) (lead : Γ ⊢[PRAAx] leads (peakScale T H) D x y u v)
    (hsave : Γ ⊢[PRAAx] le (num 27*x*P) (num 26*D*Q))
    (hrem : Γ ⊢[PRAAx] le (D*Q*E*(D*Q*E)) ((ad D x*ad D x+y*y)*(P*Z)*(P*Z)))
    (rev : Γ ⊢[PRAAx] le (x*B*Z) (x*B*E+D*Z*W))
    (hW : Γ ⊢[PRAAx] lt (num 80*W) B) :
    Γ ⊢[PRAAx] lt D (num 16*y) :=
  ordinate_lower_bound D x y E Z P Q W B hd hq
    (peak_right T H D x y u v hd root hv lead) hz hsave hrem rev hW

#print axioms saving_margin
#print axioms integral_saving_step
#print axioms partial_error_of_integral
#print axioms ordinate_lower_bound
#print axioms ordinate_lower_bound_of_peak

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
