import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPiFrozenArgument
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierDriftFactorization
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseIncrement

/-! Literal imaginary π phases can be compared to the original
rational Fourier phase using one π sample for all compact nodes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenFourierPhase

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierPhasePoint (point point_bound)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedInverseRate (rate_at rateNumerator rateDenominator)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRadiusExponentialName (sample subst_sample)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaPiFrozenArgument (frozen frozen_readback frozen_exponential_rate scaleF scaleRadius scaledData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def originalPhase (negative : Bool) (p A B T x : PTm n) : PTm n :=
  sample scaleF (scaleRadius T x) p (scaledData T (point negative A B) x)

/-- One π observation at depth `h` gives the rational Fourier phase on
both signs with a rate uniform over all rational nodes of modulus `T`. -/
theorem frozen_fourier_phase (negative : Bool) (p q h A B T x : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (cap : Γ ⊢[PRAAx] le A (T*B)) :
    let R := scaleRadius T x
    Γ ⊢[PRAAx] distanceBounded (originalPhase negative p A B T x)
      (phase negative q R (A*piNumerator h) (B*piDenominator h))
      (rateNumerator (factor R*T) (unit h) p q) (rateDenominator (unit h) p q) := by
  intro R
  let z := point negative A B
  let H := piDenominator h
  let G := piNumerator h
  have hH := (pi_guard (Γ := Γ) h).andE₁
  have hz := point_bound negative A B T one hB (le_refl one)
    (le_congr (one_mul _).eqSymm (.eqRefl _) cap)
  have actual := frozen_exponential_rate T z x h hz
  have raw := rate_at (GaussianRadiusExponentialName.nameF scaleF) (GaussianRadiusExponentialName.nameF constantF)
    (GaussianRadiusExponentialName.data R (scaledData T z x)) (GaussianRadiusExponentialName.data R (frozen h z))
    (factor R*T) (unit h) p q actual
  have read : Γ ⊢[PRAAx] frozen h z ≐ point negative (A*G) (B*H) :=
    (frozen_readback h z).eqTrans ((qmul_congr (.eqRefl z) (fraction_is_radius_point G H hH).eqSymm).eqTrans
      (point_scale negative A B G H hB hH))
  have asPhase : Γ ⊢[PRAAx] sample constantF R q (frozen h z) ≐ phase negative q R (A*G) (B*H) := by
    ipra_congr (sample constantF (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl R, .eqRefl q, read] using [phase]
  exact distance_congr (.eqRefl _) asPhase (.eqRefl _) (.eqRefl _) raw

#print axioms frozen_fourier_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFrozenFourierPhase
