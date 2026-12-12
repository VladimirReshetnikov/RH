import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerPeak
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerNearby

/-! Bound the peak ordinate before choosing the period. The
search uses only the score parameter, the height of the reference
entry and the prescribed primes, independently of grid precision. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad ad_sq)
open OrdinaryGaussianRates

variable {n : ℕ} {Γ : List (Fm PTm n)}

def heightSquare (C H : PTm n) := num 4*C+num 5+H*H
def periodHeight (C H : PTm n) := isqrt (heightSquare C H)+one

theorem peak_ordinate (C H D x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two*D))
    (hv : Γ ⊢[PRAAx] le v (H*D)) (lead : Γ ⊢[PRAAx] leads C D x y u v) :
    Γ ⊢[PRAAx] le y (periodHeight C H*D) := by
  have a : Γ ⊢[PRAAx] le (y*y) (heightSquare C H*D*D) := by
    unfold leads score at lead
    unfold heightSquare
    ipra_le sl lead+(2*𝔞 D*𝔞 C+2*𝔞 D+2*𝔞 x)*sl hx+(𝔞 H*𝔞 D+𝔞 v)*sl hv+
      2*𝔞 D*𝔞 C*𝔞 u+𝔞 (ad D u)*𝔞 (ad D u)+𝔞 u*𝔞 u with natEq (ad_sq (Γ := Γ) D x)
  have h : Γ ⊢[PRAAx] le (heightSquare C H) (periodHeight C H*periodHeight C H) :=
    le_of_lt (lt_isqrt_succ_sq _)
  ipra_cases (lt_or_le (periodHeight C H*D) y) as [bad,ok] with [a,h]
  · refine .botE _ (not_succ_le_self zero _ ?_)
    ipra_le sl a+𝔞 D*𝔞 D*sl h+sl bad*(sl bad+2+2*𝔞 (periodHeight C H)*𝔞 D)+
      2*𝔞 (periodHeight C H)*𝔞 D
  · exact ok

theorem peak_periods (p q C H D x y u v : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] Primes.prime q)
    (h : Γ ⊢[PRAAx] lt p q) (hx : Γ ⊢[PRAAx] le x (two*D))
    (hv : Γ ⊢[PRAAx] le v (H*D)) (lead : Γ ⊢[PRAAx] leads C D x y u v) :
    let A := periodHeight C H
    let a := firstPower p q A
    let b := secondPower p q A
    let F := pw p a
    let G := pw q b
    Γ ⊢[PRAAx] le y (A*D) ⋏ le one a ⋏ le a (A*q) ⋏ le b (A*q) ⋏ neg (F ≐ G) ⋏
      lt (A*F) (succ A*G) ⋏ lt (A*G) (succ A*F) :=
  .andI (peak_ordinate C H D x y u v hx hv lead)
    (nearby p q (periodHeight C H) hp hq h (le_add_left _ _))

#print axioms peak_ordinate
#print axioms peak_periods

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
