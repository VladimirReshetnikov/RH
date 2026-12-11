import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenOriginalGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddFrozenBilateralGrid
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierOddSpatialRefinement

/-! The signed frozen first-moment grid compares with the original
Fourier grid at the same physical positions and endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFrozenOriginalGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerExponentCompactBounds (fraction_bound)
open GaussianFourierAlignedSpatialGrid (uniformData subst_uniformData)
open GaussianFourierOddAlignedSpatialGrid (firstUniformBody first_uniform_at)
open GaussianFourierOddSpatialContinuity (firstObservation)
open GaussianFourierOddSpatialRefinement (uniformMoment firstUniformHalf)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRiemannRefinement (weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one multiplication_difference)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (distance_triangle)
open QSumTactics (qsum_distance_bounded)
open TwistThetaFrozenOriginalGrid (frequencyNumerator subst_frequencyNumerator sample_distance sample_endpoint_bound)
open TwistThetaGaussianSchedule (piDenominator)
open TwistThetaOddFrozenBilateralGrid (rowBody row_at bilateral_grid_error)
open TwistThetaOddFrozenSpatialQuadrature (sampleAt data subst_data sub_distance_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem readback (negative : Bool) (q h c d P j K x i : PTm n) :
    Γ ⊢[PRAAx] sampleAt negative q h c d P j K x i ≐
      qmul (fraction i P) (TwistThetaFrozenSpatialQuadrature.sampleAt negative q h c d P j K x i) :=
  qmul_associative _ _ _

private theorem first_sample_distance (negative : Bool) (q h c d P j K x R i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le i (P*K))
    (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] distanceBounded (sampleAt negative q h c d P j K x i)
      (firstObservation negative q R (frequencyNumerator h j) (piDenominator h) i P c d) (K*num 4) (unit q) :=
  distance_congr (readback negative q h c d P j K x i).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive q) (fraction_bound i P K hP (le_congr (.eqRefl _) (mul_comm P K) hi))
      (sample_distance negative q h c d P j K x R i hP hd hi cap))

private theorem first_sample_bound (negative : Bool) (q h c d P j K x R i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] le i (P*K)) (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] bounded (sampleAt negative q h c d P j K x i) (K*num 10) one :=
  bound_congr (readback negative q h c d P j K x i).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (fraction_bound i P K hP (le_congr (.eqRefl _) (mul_comm P K) hi))
      (sample_endpoint_bound negative q h c d P j K x R i hP hd hR hi cap))

private theorem first_rows (negative : Bool) (q h c d P j K x R : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowBody negative) (P*K) (data q h c d P j K x))
      (sum (firstUniformBody negative) (P*K) (uniformData q R (frequencyNumerator h j) (piDenominator h) P c d))
      ((P*K)*(K*num 4)) (unit q) := by
  apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive q)
  ipra_enter [hi] with [hP, hd, cap] using [Syn.shift, subst_data, subst_uniformData, subst_frequencyNumerator, subst_unit,
    piDenominator, GaussianArctangentDivisionAngles.quarterDenominator, GaussianGammaHalfPiName.meshAt,
    GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.orderAt, GaussianGammaHalfPiName.orderIndex,
    GaussianGammaHalfPiName.clearing, WallisFinite.Dm, BaselQuadrature.Q, PTm.subst_mul]
  ipra_scope i sh Δ
  exact distance_congr (row_at negative (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) i).eqSymm
    (first_uniform_at negative (sh q) (sh R) (frequencyNumerator (sh h) (sh j)) (piDenominator (sh h)) (sh P) (sh c) (sh d) i).eqSymm
    (.eqRefl _) (.eqRefl _) (first_sample_distance negative (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) (sh R) i
      hP hd (le_of_lt hi) cap)

/-- The signed phase retiming has a one-cell endpoint charge and a
uniform bulk charge weighted by the first-moment coordinate cap. -/
theorem odd_frozen_to_uniform (q h c d P j K x R : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] le one R)
    (cap : Γ ⊢[PRAAx] le (frequencyNumerator h j*K) (R*piDenominator h)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (weight one one P) (sum TwistThetaOddFrozenSpatialQuadrature.body (P*K) (data q h c d P j K x)))
      (uniformMoment q R (frequencyNumerator h j) (piDenominator h) P K c d)
      (num 20*K*unit q+num 8*K*K*P) (P*unit q) := by
  let U := unit q
  let k := frequencyNumerator h j
  let b := piDenominator h
  let m := weight one one P
  let N := P*K
  let y := uniformData q R k b P c d
  have hU := unit_positive (Γ := Γ) q
  have endpoints := bilateral_grid_error q h c d P j K x (K*num 10) (K*num 10) hP
    (first_sample_bound true q h c d P j K x R N hP hd hR (le_refl _) cap)
    (first_sample_bound true q h c d P j K x R zero hP hd hR (zero_le _) cap)
  have hW := positive_product (Γ := Γ) one P (le_refl one) hP
  have scaled := distance_mul_left hW hU (weight_bound one one P (le_refl one) hP)
    (sub_distance_same hU (first_rows false q h c d P j K x R hP hd cap)
      (first_rows true q h c d P j K x R hP hd cap))
  have right : Γ ⊢[PRAAx] distanceBounded
      (qmul m (qsub (sum (rowBody false) N (data q h c d P j K x)) (sum (rowBody true) N (data q h c d P j K x))))
      (uniformMoment q R k b P K c d) (num 8*K*K) U := by
    refine distance_radius_mono _ _ (one*((P*K)*(K*num 4)+(P*K)*(K*num 4))) (one*P*unit q) _ _
      (positive_product _ _ hW hU) hU (le_of_eq_add (d := zero) (by unfold U; ipra_ring)) ?_
    exact distance_congr (.eqRefl _) (multiplication_difference m (sum (firstUniformBody false) N y)
      (sum (firstUniformBody true) N y)).eqSymm (.eqRefl _) (.eqRefl _) scaled
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle _ _ _ _ _ _ _ hP hU endpoints right)

#print axioms odd_frozen_to_uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFrozenOriginalGrid
