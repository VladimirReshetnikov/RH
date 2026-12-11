import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryAmplitudes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalCoefficients

/-! Exact physical-coordinate readback of the literal parity-one
Gaussian coefficient before its quadratic character is applied. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedOddCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (canonical qmul qmul_canonical ofGaussian_canonical)
open GaussianRationalPowerAlgebra (power_one qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open TwistThetaOrdinaryAmplitudes (plainBody plain_at)
open TwistThetaOriginalCoefficients (originalTerm)
open TwistThetaOriginalGaussian (weightF weightData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem original_odd_at (p i U V x z : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    let A := succ i*U
    Γ ⊢[PRAAx] originalTerm plainBody i U V one p x z ≐
      qmul (fraction A V) (ap2 weightF p (weightData A V z)) := by
  intro A
  let s := radiusPoint A V
  let v := ap2 weightF p (weightData A V z)
  have hs : Γ ⊢[PRAAx] canonical s := ofGaussian_canonical _ _ hV
  have e := qmul_congr (Γ := Γ) (power_one s hs) (.eqRefl v)
  have f := (qmul_commutative (Γ := Γ) qone (qmul s v)).eqTrans (qmul_one_right _ (qmul_canonical _ _))
  have read : Γ ⊢[PRAAx] originalTerm plainBody i U V one p x z ≐ qmul s v := by
    simpa only [originalTerm, A, s, v, plain_at] using (qmul_congr (.eqRefl qone) e).eqTrans f
  exact read.eqTrans (qmul_congr (fraction_is_radius_point A V hV).eqSymm (.eqRefl v))

#print axioms original_odd_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNamedOddCoefficient
