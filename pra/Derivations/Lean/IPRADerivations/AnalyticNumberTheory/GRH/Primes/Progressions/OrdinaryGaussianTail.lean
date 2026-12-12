import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianRates

/-! For 0 ≤ x/D ≤ 2, 0 ≤ W/V ≤ 2 and 0 < A/P ≤ C+1,
the rate (x/D−1) W/V + P ((D−x)²−y²)/(2 A D²) is at most −1
once y² ≥ (1+6(C+1))D². Keep the unused quadratic decay
explicit for summation. All inequalities below are cleared. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad ad_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem envelope (C P A D W V x : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two*D))
    (hw : Γ ⊢[PRAAx] le W (two*V))
    (ha : Γ ⊢[PRAAx] le A (P*(C+one))) :
    Γ ⊢[PRAAx] le (two*A*D*x*W + P*V*ad D x*ad D x + two*A*D*D*V)
      (two*A*D*D*W + P*V*((one+num 6*(C+one))*D*D)) := by
  have h : Γ ⊢[PRAAx] le (ad D x*ad D x) (D*D) := by
    ipra_le 𝔞 x*sl hx with natEq (ad_sq (Γ := Γ) D x)
  ipra_le 2*𝔞 A*𝔞 D*𝔞 W*sl hx + 2*𝔞 A*𝔞 D*𝔞 D*sl hw +
    6*𝔞 D*𝔞 D*𝔞 V*sl ha + 𝔞 P*𝔞 V*sl h

theorem quadratic_cutoff (C P A D W V x y : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two*D))
    (hw : Γ ⊢[PRAAx] le W (two*V))
    (ha : Γ ⊢[PRAAx] le A (P*(C+one)))
    (hy : Γ ⊢[PRAAx] le ((one+num 6*(C+one))*D*D) (y*y)) :
    Γ ⊢[PRAAx] le (two*A*D*x*W + P*V*ad D x*ad D x + two*A*D*D*V)
      (two*A*D*D*W + P*V*y*y) := by
  ipra_le sl (envelope C P A D W V x hx hw ha) + 𝔞 P*𝔞 V*sl hy

/-- Any excess E over the cutoff improves the rate bound by P E/(2 A D²). -/
theorem quadratic_excess (C P A D W V x y E : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two*D))
    (hw : Γ ⊢[PRAAx] le W (two*V))
    (ha : Γ ⊢[PRAAx] le A (P*(C+one)))
    (hy : Γ ⊢[PRAAx] le ((one+num 6*(C+one))*D*D + E) (y*y)) :
    Γ ⊢[PRAAx] le (two*A*D*x*W + P*V*ad D x*ad D x + two*A*D*D*V + P*V*E)
      (two*A*D*D*W + P*V*y*y) := by
  ipra_le sl (envelope C P A D W V x hx hw ha) + 𝔞 P*𝔞 V*sl hy

/-- Above the larger cutoff the rate is at most −1 − P(y²−D²)/(4 A D²). -/
theorem quadratic_half (C P A D W V x y : PTm n)
    (hx : Γ ⊢[PRAAx] le x (two*D))
    (hw : Γ ⊢[PRAAx] le W (two*V))
    (ha : Γ ⊢[PRAAx] le A (P*(C+one)))
    (hy : Γ ⊢[PRAAx] le ((one+num 12*(C+one))*D*D) (y*y)) :
    Γ ⊢[PRAAx] le (two*(two*A*D*x*W + P*V*ad D x*ad D x + two*A*D*D*V) + P*V*y*y)
      (two*(two*A*D*D*W + P*V*y*y) + P*V*D*D) := by
  ipra_le 2*sl (envelope C P A D W V x hx hw ha) + 𝔞 P*𝔞 V*sl hy

#print axioms quadratic_cutoff
#print axioms quadratic_excess
#print axioms quadratic_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
