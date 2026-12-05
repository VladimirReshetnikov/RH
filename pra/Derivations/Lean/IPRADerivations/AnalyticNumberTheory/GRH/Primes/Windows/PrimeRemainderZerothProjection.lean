import IPRADerivations.Analysis.Gamma.Names.Symmetry.GaussianGammaRealValues
import IPRADerivations.Analysis.FiniteOperations.PeriodicGrids.Observations.GaussianSignedObservationReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothCenteredEuler

/-! Real-coordinate comparison for the actual zeroth centered prime value. -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (Data positiveMoment negativeMoment)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianGammaRealValues (projection projection_distance projection_represents)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner
  (canonical canonical_unique ofGaussian_canonical ofGaussian_represents positive_product qadd qmul qmul_canonical)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianSignedObservationReadback (realProjection)
open PrimeRemainderCenteredTransform (rateAt)
open PrimeRemainderEulerPoleCharge (chargedMoment)
open PrimeRemainderZerothCenteredEuler (finiteTransform finite_transform_against_charged)
open PrimeRemainderZerothCenteredReadback
  (centerSample centeredDenominator normalizedCentered slopeSample terminalData)
open PrimeRemainderZerothChargeBounds (constantMass linearMass)
open PrimeRemainderZerothPoleComparison (radius_reciprocal)
open PrimeRemainderZerothPrimeMass (hinge_denominator_positive normalizedPrimeMass)
open RationalGaussianEmbedding
  (axis axis_add axis_congr axis_multiply axis_negative canonical_axis_roundtrip embed embed_add embed_axis
    embed_canonical embed_from_representation embed_multiply embed_negative native)
open RationalGaussianRealPart (embed_congr real_add real_product)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The metric real projection agrees with the projection used by the
original signed lattice rounding. -/
theorem projection_readback (z : PTm n) :
    Γ ⊢[PRAAx] projection z ≐ realProjection z := by
  let R := native (ComplexLogarithmRemainder.re (rawGaussian z))
  let D := rawDen z
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  exact canonical_unique _ _ R D (embed_canonical _) (ofGaussian_canonical _ _ hD) hD
    (projection_represents z (rawGaussian z) D (raw_represents z)) (ofGaussian_represents R D hD)

private theorem radius_axis (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] axis (radiusPoint A D) := by
  let z := normalize (ZT.ofNat A) D
  have read : Γ ⊢[PRAAx] embed z ≐ radiusPoint A D :=
    canonical_unique _ _ (radiusNumerator A) D (embed_canonical _) (ofGaussian_canonical _ _ hD) hD
      (embed_from_representation z _ D (normalize_preserves_value _ _ hD))
      (radius_represents A D hD)
  exact axis_congr read (embed_axis z)

private theorem projection_sub (q r : PTm n) :
    Γ ⊢[PRAAx] projection (qsub q r) ≐ qsub (projection q) (projection r) :=
  (embed_congr (real_add q (qnegative r))).eqTrans ((embed_add _ _).eqTrans
    (qadd_congr (.eqRefl _) ((embed_congr (fst_pair _ _)).eqTrans (embed_negative _))))

private theorem projection_mul_real (z A : PTm n)
    (hA : Γ ⊢[PRAAx] canonical A) (realA : Γ ⊢[PRAAx] axis A) :
    Γ ⊢[PRAAx] projection (qmul z A) ≐ qmul (projection z) A := by
  have e : Γ ⊢[PRAAx] embed (fstT A) ≐ A := canonical_axis_roundtrip A hA realA
  exact (embed_congr (congrFst (qmul_congr (.eqRefl _) e.eqSymm))).eqTrans
    ((embed_congr (real_product z (fstT A))).eqTrans
      ((embed_multiply _ _).eqTrans (qmul_congr (.eqRefl _) e)))

private theorem qsub_axis (q r : PTm n) (hq : Γ ⊢[PRAAx] axis q) (hr : Γ ⊢[PRAAx] axis r) :
    Γ ⊢[PRAAx] axis (qsub q r) := axis_add q (qnegative r) hq (axis_negative r hr)

/-- The literal geometric transform is a real code, before comparison
with the possibly complex finite name observation. -/
theorem finite_projection (data : Data) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x)) :
    Γ ⊢[PRAAx] projection (finiteTransform data x) ≐ finiteTransform data x := by
  let a := scalarAt data.grid.scale x
  let b := pw a (num 3)
  let P := phi (scalarAt data.arithmetic.modulus x)
  let K := scalarAt (PrimeRemainderGeometricHinge.lastCutoff data.grid data.horizon) x
  let F := fact (scalarAt data.arithmetic.horizon x)
  let D := centeredDenominator data x
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hq))
  have hKF : Γ ⊢[PRAAx] le one (fact K*F) := positive_product _ _
    (GammaEulerMesh.factorial_positive K) (GammaEulerMesh.factorial_positive _)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hP
    (positive_product _ _ hKF (hinge_denominator_positive data.grid data.horizon x))
  have numerator : Γ ⊢[PRAAx] axis (normalizedCentered data x) :=
    qsub_axis _ _ (radius_axis (positiveMoment data x) D hD) (radius_axis (negativeMoment data x) D hD)
  have inverse : Γ ⊢[PRAAx] axis (GaussianRationalReciprocal.reciprocal (rateAt a one)) :=
    axis_congr (radius_reciprocal one b (le_refl _) (pw_one_le ha (num 3))).eqSymm
      (radius_axis b one (le_refl _))
  exact canonical_axis_roundtrip _ (qmul_canonical _ _) (axis_multiply _ _ numerator inverse)

/-- In the real coordinate, the original charged transform uses only
the real component of the Gaussian center observation. -/
theorem project_center_replacement (q a E C : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] projection (chargedMoment q a one E (projection C)) ≐
      projection (chargedMoment q a one E C) := by
  let b := pw a (num 3)
  let t := rateAt a one
  let A := GaussianRationalReciprocal.reciprocal t
  let N := qsub (GaussianRationalQuotientPerturbation.quotient E
    (qadd GaussianRationalReciprocal.qone t)) (PrimeRemainderEulerPoleCharge.poleCharge q b one)
  have ax : Γ ⊢[PRAAx] axis A :=
    axis_congr (radius_reciprocal one b (le_refl _) (pw_one_le ha (num 3))).eqSymm (radius_axis b one (le_refl _))
  have can : Γ ⊢[PRAAx] canonical A := GaussianRationalReciprocal.reciprocal_canonical _
  have idempotent : Γ ⊢[PRAAx] projection (projection C) ≐ projection C :=
    canonical_axis_roundtrip _ (embed_canonical _) (embed_axis _)
  have e : Γ ⊢[PRAAx] projection (qsub N (projection C)) ≐ projection (qsub N C) :=
    (projection_sub N (projection C)).eqTrans
      ((qsub_congr (.eqRefl _) idempotent).eqTrans (projection_sub N C).eqSymm)
  exact (projection_mul_real _ A can ax).eqTrans
    ((qmul_congr e (.eqRefl A)).eqTrans (projection_mul_real _ A can ax).eqSymm)

/-- A quantitative limit of the literal signed finite zeroth transform.
The returned value is the real projection of the actual Euler sample. -/
theorem finite_against_projected_charged (data : Data) (E C r x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hOrder : Γ ⊢[PRAAx] scalarAt data.grid.order x ≐ zero) :
    let a := scalarAt data.grid.scale x
    let q := scalarAt data.arithmetic.modulus x
    let b := pw a (num 3)
    let U := unit r
    (Γ ⊢[PRAAx] distanceBounded (normalizedPrimeMass data.grid data.horizon (terminalData data) x)
      (qmul (radiusPoint b (succ b)) E) one U) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (slopeSample data x) (linearMass data.grid data.horizon x))
      (PrimeRemainderEulerPoleCharge.poleCharge q b one) two U) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (centerSample data x) (constantMass data.grid data.horizon x)) (projection C) two U) →
    (Γ ⊢[PRAAx] distanceBounded (finiteTransform data x) (projection (chargedMoment q a one E C)) (num 5*b) U) := by
  intro a q b U hPrime hPole hCenter
  have near := finite_transform_against_charged data E (projection C) r x ha hq hOrder hPrime hPole hCenter
  exact distance_congr (finite_projection data x ha hq) (project_center_replacement q a E C ha)
    (.eqRefl _) (.eqRefl _) (projection_distance _ _ _ _ (unit_positive r) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothProjection
