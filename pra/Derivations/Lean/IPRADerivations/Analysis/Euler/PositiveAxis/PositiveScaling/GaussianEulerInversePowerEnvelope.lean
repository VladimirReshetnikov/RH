import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerPositiveScalingConstant
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalRealSamples
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianRealNameExponentialNonnegative
import IPRADerivations.Analysis.SpecialFunctions.DampingPower.GaussianNamedDampingPowerRealSamples
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalAxisEnvelope
import IPRADerivations.Core.BinderTactics

/-! The actual inverse-power sample has the rounded positive envelope. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerInversePowerEnvelope

open_ipra
open GaussianEulerPositiveScalingConstant
  (exponentF exponentData radius inverseF inverseData exponentClock source exponent_at inverse_input)
open GaussianRationalHorner (ofGaussian qmul canonical_congr qmul_canonical)
open RationalGaussianEmbedding (axis axis_congr axis_multiply subst_axis)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianRationalAxisMajorant (dominates)
open GaussianRationalAxisEnvelope (envelope dominates_sample)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exponent_real (z B a b : PTm n) (h : Γ ⊢[PRAAx] axis (ofGaussian z B)) :
    Γ ⊢[PRAAx] realSamples exponentF (exponentData z B a b) := by
  unfold realSamples
  ipra_enter with [h] using [subst_axis, GaussianRationalHorner.subst_ofGaussian]
  let Z := Syn.shift z
  let E := Syn.shift B
  let u := Syn.shift a
  let v := Syn.shift b
  let p : PTm (n+1) := var 0
  have read := exponent_at (Γ := Γ.map Fm.shift) p Z E u v
  exact .andI (canonical_congr read (qmul_canonical _ _))
    (axis_congr read.eqSymm (axis_multiply _ _ h (GaussianPositiveRationalLogarithm.sample_axis _ _ _)))

/-- One unit of lower sampling error is enough for the two-unit norm envelope. -/
theorem inverse_dominated (p z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] source B a b) (ha : Γ ⊢[PRAAx] axis (ofGaussian z B)) :
    let q := ap2 inverseF p (inverseData z B a b)
    Γ ⊢[PRAAx] dominates q (envelope q (unit p)) := by
  intro q
  have hn := GaussianNamedDampingPowerRealSamples.negative_real exponentF _ (exponent_real z B a b ha)
  have facts := GaussianEulerVerticalRealSamples.original_exponential_real_at (negativeF exponentF)
    (radius z B a b) (negativeData (exponentData z B a b)) p hn
  exact dominates_sample q (unit p) (unit_positive p) facts.andE₁ facts.andE₂
    (GaussianRealNameExponentialNonnegative.original_observation_nonnegative (negativeF exponentF)
      (radius z B a b) (negativeData (exponentData z B a b)) p (inverse_input z B a b hs) hn)

#print axioms inverse_dominated

end LeanProofs.IPRA.Analysis.GaussianEulerInversePowerEnvelope
