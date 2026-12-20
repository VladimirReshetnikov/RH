import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalModelComposition
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianRealPolynomial
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalExponentialSquare

/-! The original signed model is real at a rational node. Its comparison
with a Gaussian centered transform needs only the real part of the center. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalModelProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNaturalPowerSeries (geometricNumerator powerSeries power_series_at_ratio)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeModelGuard
  (scaledDenominator scaledNormalizer scaled_denominator_positive)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerVerticalExponentialSquare (projection_idempotent)
open GaussianGammaRealValues (projection projection_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (canonical ofGaussian_canonical qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open PrimeRemainderCenteredTransform (transform)
open PrimeRemainderEulerMeanRows (poleAndConstant)
open PrimeRemainderLocalMeshOperands (meshBase meshIncrement mesh_increment_positive)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderRationalModelComposition
  (model_against_finite_transform scaledCenter scaledHarmonic scaledPrime)
open PrimeRemainderRealPolynomial
  (radius_axis projection_sub_congr_right projection_mul_axis_congr_left)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteTransform (transform_readback)
open RationalGaussianEmbedding
  (axis axis_add axis_congr axis_multiply axis_negative canonical_axis_roundtrip)
open RationalGaussianRealPart (embed_congr)
open SignedGammaGeometricPowerSeries (nodeScale)
open SignedGammaGeometricRowPayment (modelValue)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both original signed power series at the actual rational base have
natural numerators over the same positive denominator. -/
theorem scaled_model_is_real (data : Data) (x U V : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hV : Γ ⊢[PRAAx] le one V) :
    let M := qmul (scaledNormalizer data x)
      (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x (radiusPoint U V))
    Γ ⊢[PRAAx] projection M ≐ M := by
  intro M
  let N := scalarAt data.horizon x
  let z := radiusPoint U V
  let A := nodeScale data.grid data.horizon x
  let P := powerSeries (sourcePos data) N x z
  let B := powerSeries (sourceNeg data) N x z
  have scale : Γ ⊢[PRAAx] axis A := radius_axis _ one (le_refl one)
  have row (f : PTm 2) : Γ ⊢[PRAAx] axis (powerSeries f N x z) :=
    axis_congr (power_series_at_ratio f N x U V hV).eqSymm
      (radius_axis (geometricNumerator f N x U V) (pw V N) (pw_one_le hV N))
  have signed : Γ ⊢[PRAAx] axis (qsub P B) :=
    axis_add P (qnegative B) (row _) (axis_negative B (row _))
  have norm : Γ ⊢[PRAAx] axis (scaledNormalizer data x) :=
    radius_axis _ (scaledDenominator data x) (scaled_denominator_positive data x ha hS hq)
  exact canonical_axis_roundtrip M (qmul_canonical _ _)
    (axis_multiply _ _ norm (axis_multiply A _ scale signed))

/-- At any positive physical vertex, the real coordinate of the
centered transform uses precisely the real coordinate of the center. -/
theorem transform_center_projection (q a g Q j F C : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hQ : Γ ⊢[PRAAx] le one Q) :
    let P := qsub F (poleAndConstant q (meshBase a Q) (meshIncrement a g Q j))
    let t := physicalPoint a g Q j
    Γ ⊢[PRAAx] projection (transform P (projection C) t) ≐ projection (transform P C t) := by
  intro P t
  let b := meshBase a Q
  let m := meshIncrement a g Q j
  let B := radiusPoint b (b+m)
  let R := radiusPoint b m
  let H := qsub (qmul R (qmul B F)) (qmul (meanFactor q) (qmul R R))
  have hm : Γ ⊢[PRAAx] le one m := mesh_increment_positive a g Q j hg hQ
  have hc : Γ ⊢[PRAAx] canonical R := ofGaussian_canonical _ _ hm
  have hr : Γ ⊢[PRAAx] axis R := radius_axis b m hm
  have changeCenter := projection_sub_congr_right H
    (projection_mul_axis_congr_left hc hr (projection_idempotent C))
  exact (embed_congr (congrFst (transform_readback q a g Q j F (projection C) ha hg hQ))).eqTrans
    (changeCenter.eqTrans (embed_congr (congrFst (transform_readback q a g Q j F C ha hg hQ))).eqSymm)

/-- Compare the actual real normalized model with the real coordinate
of the finite Euler transform using the stored real-center estimate. -/
theorem model_against_projected_finite_transform (data : Data) (x U V Q j F C E₁ E₂ E₃ D : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hV : Γ ⊢[PRAAx] le one V)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D) :
    let a := scalarAt data.grid.scale x
    let q := scalarAt data.arithmetic.modulus x
    let z := radiusPoint U V
    let b := meshBase a Q
    let m := meshIncrement a one Q j
    let R := radiusPoint b m
    let B := radiusPoint b (b+m)
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime data x z) (qmul R (qmul B F)) E₁ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledHarmonic data x z) (qmul (meanFactor q) (qmul R R)) E₂ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledCenter data x z) (qmul (projection C) R) E₃ D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (scaledNormalizer data x)
      (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z))
      (projection (transform (qsub F (poleAndConstant q b m)) C (physicalPoint a one Q j)))
      (E₁+E₂+E₃) D) := by
  intro a q z b m R B prime pole center
  have near := model_against_finite_transform data x z Q j F (projection C) E₁ E₂ E₃ D
    ha hS hq hQ hD prime pole center
  exact distance_congr (scaled_model_is_real data x U V ha hS hq hV)
    (transform_center_projection q a one Q j F C ha (le_refl one) hQ) (.eqRefl _) (.eqRefl D)
    (projection_distance _ _ _ D hD near)

/-- Transport the real original model to the real coordinate of a
common analytic target through the actual finite Euler observation. -/
theorem model_against_projected_target (data : Data) (x U V Q j F C T E₁ E₂ E₃ E₄ D : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hV : Γ ⊢[PRAAx] le one V)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D) :
    let a := scalarAt data.grid.scale x
    let q := scalarAt data.arithmetic.modulus x
    let z := radiusPoint U V
    let b := meshBase a Q
    let m := meshIncrement a one Q j
    let R := radiusPoint b m
    let B := radiusPoint b (b+m)
    let A := transform (qsub F (poleAndConstant q b m)) C (physicalPoint a one Q j)
    (Γ ⊢[PRAAx] distanceBounded (scaledPrime data x z) (qmul R (qmul B F)) E₁ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledHarmonic data x z) (qmul (meanFactor q) (qmul R R)) E₂ D) →
    (Γ ⊢[PRAAx] distanceBounded (scaledCenter data x z) (qmul (projection C) R) E₃ D) →
    (Γ ⊢[PRAAx] distanceBounded A T E₄ D) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (scaledNormalizer data x)
      (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z))
      (projection T) (E₁+E₂+E₃+E₄) D) := by
  intro a q z b m R B A prime pole center target
  have finite := model_against_projected_finite_transform data x U V Q j F C E₁ E₂ E₃ D
    ha hS hq hV hQ hD prime pole center
  exact distance_triangle_same _ _ _ _ _ D hD finite (projection_distance A T E₄ D hD target)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalModelProjection
