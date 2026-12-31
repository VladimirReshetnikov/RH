import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayOrder
import IPRADerivations.Analysis.Names.Order.GaussianNamedDyadicFloor
import IPRADerivations.Analysis.Names.Rates.Transport.GaussianNamedRateRadius

/-! # Certified lower dyadic cuts of exp(−S/Q)

Cut the nonnegative representative at one observation and compare
the resulting constant with the original decay evaluator. The grid
denominator depends only on precision, including at the origin.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianEulerDecayLowerCut

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayOrder (signedTime original_decay_nonnegative_representative)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedPositiveExponentialOrder (realOrder positiveSamples)
open GaussianRationalMetric (distanceBounded)
open GaussianRealExponentialPositiveRepresentative (positiveF positiveData positive_regular
  sample_nonnegative sample_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (S Q p : PTm n) : PTm n :=
  GaussianNamedDyadicFloor.numerator positiveF (positiveData (signedTime S Q)) p

ipra_subst numerator [signedTime]

theorem positive_samples (x : PTm n) : Γ ⊢[PRAAx] positiveSamples positiveF (positiveData x) := by
  ipra_enter
  exact sample_nonnegative (Syn.shift x) (var 0)

theorem order (S Q p : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] realOrder constantF decayF (radiusPoint (numerator S Q p) (unit p)) (decayData S Q) :=
  GaussianNamedDyadicFloor.order_to positiveF decayF _ _ p (positive_regular _) (positive_samples _)
    (original_decay_nonnegative_representative S Q hQ)

theorem proximity (S Q p t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (numerator S Q p) (unit p)) (ap2 decayF t (decayData S Q))
      (num 3*unit t+unit p) (unit p*unit t) :=
  GaussianNamedDyadicFloor.proximity positiveF decayF _ _ p t (sample_nonnegative _ _) (sample_canonical _ _)
    (original_decay_nonnegative_representative S Q hQ)

theorem rate (S Q p : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] independentRate constantF decayF (radiusPoint (numerator S Q p) (unit p)) (decayData S Q)
      (num 3) (unit p) :=
  GaussianNamedDyadicFloor.rate positiveF decayF _ _ p (sample_nonnegative _ _) (sample_canonical _ _)
    (original_decay_nonnegative_representative S Q hQ)

/-- Two extra binary places pay for both rounding and observation. -/
theorem dyadic (S Q p : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let k := succ (succ p)
    let a := numerator S Q k
    let b := unit k
    Γ ⊢[PRAAx] le one b ⋏ realOrder constantF decayF (radiusPoint a b) (decayData S Q) ⋏
      independentRate constantF decayF (radiusPoint a b) (decayData S Q) one (unit p) := by
  refine .andI (unit_positive _) (.andI (order S Q _ hQ) ?_)
  refine GaussianNamedRateRadius.weaken _ _ _ _ _ _ _ _ (unit_positive _) (unit_positive p) ?_
    (rate S Q (succ (succ p)) hQ)
  apply le_of_eq_add (d := unit p)
  exact (congrMul (.eqRefl _) ((pw_succ two (succ p)).eqTrans
    (congrMul (pw_succ two p) (.eqRefl _)))).eqTrans (by unfold unit; ipra_ring)

#print axioms subst_numerator
#print axioms positive_samples
#print axioms order
#print axioms proximity
#print axioms rate
#print axioms dyadic

end LeanProofs.IPRA.Analysis.GaussianEulerDecayLowerCut
