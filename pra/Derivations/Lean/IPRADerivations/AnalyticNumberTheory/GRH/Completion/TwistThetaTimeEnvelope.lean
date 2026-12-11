import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInversePowerEnvelope
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalAxisEnvelope

/-! A common finite positive radius for the theta time factor, at the original inverse clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTimeEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerPositiveScalingConstant (inverseF inverseData inverse_regular)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalAxisMajorant (dominates)
open GaussianRationalAxisEnvelope (envelope)
open GaussianPositiveRealArithmetic (positive numerator)
open GaussianRationalHorner (qadd qmul canonical_unique ofGaussian_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_sum)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReciprocalHorner (qadd_commutative qsub_add_cancel)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The data of u^(-2/k) in the original inverse evaluator. -/
abbrev timeData (k U V : PTm n) : PTm n :=
  inverseData (radiusNumerator (num 4)) (two*k) U V

abbrev timeSample (p k U V : PTm n) : PTm n := ap2 inverseF p (timeData k U V)

/-- A fixed positive majorant formed from one actual time observation. -/
abbrev timeMajorant (p k U V : PTm n) : PTm n := envelope (timeSample p k U V) (unit p)

abbrev timeNumerator (p k U V : PTm n) : PTm n := numerator (fstT (timeMajorant p k U V))
abbrev timeDenominator (p k U V : PTm n) : PTm n := denominatorOf (fstT (timeMajorant p k U V))

private theorem radius_offset (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] embed (fraction two P) ≐ radiusPoint two P := by
  have h := embed_from_representation (fraction two P) (ZT.ofNat two) P (fraction_represents two P hP)
  exact canonical_unique _ _ (radiusNumerator two) P (embed_canonical _)
    (ofGaussian_canonical _ _ hP) hP h (radius_represents two P hP)

private theorem offset_distance (q P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] distanceBounded (envelope q P) q two P := by
  let shift := embed (fraction two P)
  have core : Γ ⊢[PRAAx] qsub (qadd q shift) q ≐ shift :=
    (qsub_congr (qadd_commutative q shift) (.eqRefl q)).eqTrans
    (qsub_add_cancel shift q (embed_canonical _))
  exact bound_congr (core.eqTrans (radius_offset P hP)).eqSymm (.eqRefl _) (.eqRefl _)
    (radius_bounded two P hP)

/-- A single observed, positive radius bounds the actual time-factor
magnitude. The radius is independent of the two theta indices. -/
theorem time_radius (p k U V : PTm n) (hk : Γ ⊢[PRAAx] le two k)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] (positive (timeMajorant p k U V)) ⋏
      (le one (timeDenominator p k U V) ⋏
        bounded (timeSample p k U V) (timeNumerator p k U V) (timeDenominator p k U V)) := by
  have hF := Common.one_le_two_mul k (le_trans Common.one_le_two hk)
  have axis := (GaussianPositiveExponentialTermBound.actual_positive_fraction (num 4) (two*k) hF).andE₁
  have d := GaussianEulerInversePowerEnvelope.inverse_dominated p (radiusNumerator (num 4)) (two*k) U V
    (.andI hF (.andI hU hV)) axis
  exact .andI (.andI d.andE₁ d.andE₂.andE₁)
    (.andI (RationalArgmin.denominator_positive _) d.andE₂.andE₂)

/-- The fixed positive majorant differs from any independently requested
original time-factor observation by at most 3/2^p + 1/2^q. -/
theorem time_majorant_distance (p q k U V : PTm n) (hk : Γ ⊢[PRAAx] le two k)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] distanceBounded (timeMajorant p k U V) (timeSample q k U V)
      (num 3*unit q+unit p) (unit p*unit q) := by
  let x := timeData k U V
  let P := unit p
  let Qr := unit q
  have hP := unit_positive (Γ := Γ) p
  have hQ := unit_positive (Γ := Γ) q
  have hPQ := positive_product P Qr hP hQ
  have hF := Common.one_le_two_mul k (le_trans Common.one_le_two hk)
  have reg := inverse_regular (radiusNumerator (num 4)) (two*k) U V (.andI hF (.andI hU hV))
  have retime := GaussianNameEquivalence.point_at inverseF x p q reg
  have near : Γ ⊢[PRAAx] distanceBounded (timeMajorant p k U V) (timeSample p k U V) (two*Qr) (P*Qr) :=
    distance_radius_mono _ _ _ _ _ _ hP hPQ
      (le_of_eq_add (d := zero) (by ipra_ring)) (offset_distance (timeSample p k U V) P hP)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [P, Qr]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hPQ near retime)

/-- Use the fixed positive time majorant for a product with any row
already dominated by a positive real-axis Gaussian point. -/
theorem time_product_dominated (p k U V row majorant : PTm n) (hk : Γ ⊢[PRAAx] le two k)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hrow : Γ ⊢[PRAAx] dominates row majorant) :
    Γ ⊢[PRAAx] dominates (qmul (timeSample p k U V) row) (qmul (timeMajorant p k U V) majorant) := by
  let w := timeMajorant p k U V
  let q := timeSample p k U V
  have fixed := time_radius p k U V hk hU hV
  have htime : Γ ⊢[PRAAx] GaussianRationalSumMajorant.majorized q (fstT w) :=
    .andI fixed.andE₁.andE₂ fixed.andE₂.andE₂
  have product := GaussianRationalSumMajorant.majorized_multiply q row (fstT w) (fstT majorant) htime hrow.andE₂
  exact .andI (RationalGaussianEmbedding.axis_multiply w majorant fixed.andE₁.andE₁ hrow.andE₁)
    (GaussianRationalSumMajorant.majorized_congr (.eqRefl _)
      (GaussianPositiveExponentialProduct.real_product w majorant hrow.andE₁).eqSymm product)

/-- Increasing the fixed observed radius by two units at its observation
clock bounds every later sample of the same native time factor. -/
theorem later_time_radius (p q k U V : PTm n) (hk : Γ ⊢[PRAAx] le two k)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (later : Γ ⊢[PRAAx] le p q) :
    let M := timeNumerator p k U V
    let D := timeDenominator p k U V
    Γ ⊢[PRAAx] bounded (timeSample q k U V) (M*unit p+two*D) (D*unit p) := by
  intro M D
  let z : PTm n := radiusNumerator (num 4)
  let w := timeSample p k U V
  let v := timeSample q k U V
  have hF := Common.one_le_two_mul k (le_trans Common.one_le_two hk)
  have reg := inverse_regular z (two*k) U V (.andI hF (.andI hU hV))
  have raw := GaussianNameEquivalence.point_at_later inverseF (timeData k U V) p q reg later
  have initial := (time_radius p k U V hk hU hV).andE₂
  have final := bounded_sum w (qsub v w) M D two (unit p) initial.andE₁ (unit_positive p) initial.andE₂ raw
  have canon := GaussianRadiusExponentialName.sample_canonical (Γ := Γ)
    (GaussianNameRingLaws.negativeF GaussianEulerPositiveScalingConstant.exponentF)
    (GaussianEulerPositiveScalingConstant.radius z (two*k) U V) q
    (GaussianNameRingLaws.negativeData (GaussianEulerPositiveScalingConstant.exponentData z (two*k) U V))
  exact bound_congr (GaussianRationalLinearProduct.add_sub_right w v canon) (.eqRefl _) (.eqRefl _) final

#print axioms time_radius
#print axioms time_majorant_distance
#print axioms time_product_dominated
#print axioms later_time_radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTimeEnvelope
