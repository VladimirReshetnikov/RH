import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenSpatialQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddPeriodizedFourierFold
import IPRADerivations.Analysis.Euler.CompactExhaustion.ParameterBounds.GaussianEulerExponentCompactBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWrappedFiniteFourierPhase

/-! The literal first-moment periodized Fourier coefficients with one frozen rational π. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFrozenSpatialQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootConjugateComplement (conjugateBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerExponentCompactBounds (fraction_bound negative_distance)
open GaussianFourierOddPeriodization (firstWeight subst_firstWeight)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierPhaseIncrement (phase)
open GaussianRadiusExponentialLipschitzRate (factor subst_factor)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFlatMatrixSum (flatBody)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded bounded qsub subst_qsub)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianRationalRiemannRefinement (weight_bound)
open GaussianRationalRiemannRefinement renaming weight → meshWeight
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open QSumTactics (qsum_distance_add_same qsum_distance_bounded)
open TwistThetaGaussianSchedule (piNumerator piDenominator)
open TwistThetaFrozenSpatialQuadrature (radius phasePayment subst_phasePayment cellBudget)
open TwistThetaPeriodizedFourierFold (matrixData subst_matrixData)
open TwistThetaOddPeriodizedFourierFold (matrix spatialCoefficient signed_row)
open TwistThetaPiFrozenArgument (scaleRadius subst_scaleRadius)
open TwistThetaSignedPeriodizedRows (reflectedIndex subst_reflectedIndex)
open TwistThetaWrappedFiniteFourierPhase (forwardBudget wrapped_forward_at wrapped_backward_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sub_distance_same {a b u v E F D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D)
    (h₁ : Γ ⊢[PRAAx] distanceBounded a b E D) (h₂ : Γ ⊢[PRAAx] distanceBounded u v F D) :
    Γ ⊢[PRAAx] distanceBounded (qsub a u) (qsub b v) (E+F) D :=
  qsum_distance_add_same hD h₁ (negative_distance u v F D hD h₂)

theorem first_weight_bound (p a P c d T : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] le a (T*P)) : Γ ⊢[PRAAx] bounded (firstWeight p a P c d) (T*two) one :=
  bounded_product_one (fraction_bound a P T hP ha)
    (observation_bound p (c*(a*a)) (d*(P*P)) (positive_product _ _ hd (positive_product _ _ hP hP)))

def sampleAt (negative : Bool) (s h c d P j K x t : PTm n) : PTm n :=
  qmul (firstWeight s t P c d)
    (phase negative s (radius j K x) ((two*(j*t))*piNumerator h) (P*piDenominator h))
ipra_subst sampleAt [subst_firstWeight, phase, two, one, TwistThetaGaussianSchedule.piNumerator,
  TwistThetaGaussianSchedule.piDenominator, GaussianArctangentDivisionAngles.quarterDenominator,
  GaussianGammaHalfPiName.meshAt, GaussianGammaHalfPiName.meshIndex, GaussianGammaHalfPiName.orderAt,
  GaussianGammaHalfPiName.orderIndex, GaussianGammaHalfPiName.clearing, WallisFinite.Dm, BaselQuadrature.Q]

def cell (s h c d P j K x t : PTm n) : PTm n :=
  qsub (sampleAt false s h c d P j K x t) (sampleAt true s h c d P j K x (reflectedIndex P t))
ipra_subst cell [subst_reflectedIndex]

private def cellTerm : PTm 9 :=
  cell (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 0)

def body : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) cellTerm

def data (s h c d P j K x : PTm n) : PTm n := pairVector 7 ![s,h,c,d,P,j,K,x]
ipra_subst data [pairVector, subst_pairT]

theorem cell_at (s h c d P j K x t : PTm n) : Γ ⊢[PRAAx]
    inst2 body t (data s h c d P j K x) ≐ cell s h c d P j K x t := by
  simpa [inst2, body, data, cellTerm, subst_cell] using subst_pairVector_eq (Γ := Γ) cellTerm t ![s,h,c,d,P,j,K,x]

private theorem reflected_bound (P K t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (ht : Γ ⊢[PRAAx] lt t (P*K)) : Γ ⊢[PRAAx] le (reflectedIndex P t) (P*K) := by
  have step : Γ ⊢[PRAAx] lt (quo t P) K := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hP) ht
  exact le_trans (GaussianMonicResidualRadius.monus_le_left _ _)
    (le_congr (mul_comm P (succ (quo t P))) (.eqRefl _) (mul_le_mul_left P step))

theorem frozen_spatial_cell (p s q h c d P j K x y t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] le one d) (hq : Γ ⊢[PRAAx] le s q) (ht : Γ ⊢[PRAAx] lt t (P*K))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (funded : Γ ⊢[PRAAx] phasePayment s h j K x) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (flatBody matrix) t (pairT P (matrixData p q c d P j)))
      (cell q h c d P j K x t) (K*cellBudget) (unit s) := by
  let u := reflectedIndex P t
  let T := j*K
  have hU := unit_positive (Γ := Γ) s
  have right : Γ ⊢[PRAAx] le (j*t) (T*P) := le_congr (.eqRefl _) (by unfold T; ipra_ring)
    (mul_le_mul_left j (le_of_lt ht))
  have left : Γ ⊢[PRAAx] le (j*u) (T*P) := le_congr (.eqRefl _) (by unfold T; ipra_ring)
    (mul_le_mul_left j (reflected_bound P K t hP ht))
  have front := distance_mul_left_one hU (first_weight_bound q t P c d K hP hd (le_congr (.eqRefl _) (mul_comm P K) (le_of_lt ht)))
    (wrapped_forward_at p s q h (j*t) P T x y hP hq right hp funded)
  have back := distance_mul_left_one hU (first_weight_bound q u P c d K hP hd (le_congr (.eqRefl _) (mul_comm P K) (reflected_bound P K t hP ht)))
    (wrapped_backward_at p s q h (j*u) P T x y hP hq left hp funded)
  exact distance_congr (signed_row p q c d P j t hP).eqSymm (.eqRefl _) (by unfold cellBudget; ipra_ring) (.eqRefl _)
    (sub_distance_same hU front back)

/-- A periodized Fourier coefficient and its paired frozen quadrature
have the same spatial resolution. Only the phase error accumulates. -/
theorem frozen_spatial_quadrature (p s q h c d P j K x y : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (hq : Γ ⊢[PRAAx] le s q) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (funded : Γ ⊢[PRAAx] phasePayment s h j K x) :
    Γ ⊢[PRAAx] distanceBounded (spatialCoefficient p q c d P j K)
      (qmul (meshWeight one one P) (sum body (P*K) (data q h c d P j K x))) (K*(K*cellBudget)) (unit s) := by
  let w := matrixData p q c d P j
  let z := data q h c d P j K x
  have hU := unit_positive (Γ := Γ) s
  have hW := positive_product (Γ := Γ) one P (le_refl one) hP
  have error : Γ ⊢[PRAAx] distanceBounded (sum (flatBody matrix) (P*K) (pairT P w)) (sum body (P*K) z)
      ((P*K)*(K*cellBudget)) (unit s) := by
    apply qsum_distance_bounded (flatBody matrix) body (P*K) (pairT P w) z (K*cellBudget) (unit s) hU
    ipra_enter [ht] with [hP, hd, hq, hp, funded] using [w, z, Syn.shift, subst_pairT, subst_matrixData, subst_data,
      phasePrecisionFloor, unit, subst_phasePayment, PTm.subst_mul, cellBudget, forwardBudget, conjugateBudget,
      CharacterRootComplement.complementProductBudget, CharacterRootPhaseCutoffs.productBudget]
    let sh (u : PTm n) := Syn.shift u
    let t : PTm (n+1) := var 0
    exact distance_congr (.eqRefl _) (cell_at (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K) (sh x) t).eqSymm
      (.eqRefl _) (.eqRefl _) (frozen_spatial_cell (sh p) (sh s) (sh q) (sh h) (sh c) (sh d) (sh P) (sh j) (sh K)
        (sh x) (sh y) t hP hd hq ht hp funded)
  have scaled := distance_mul_left hW hU (weight_bound one one P (le_refl one) hP) error
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hU) hU
    (le_of_eq_add (d := zero) (by ipra_ring)) scaled

#print axioms frozen_spatial_cell
#print axioms frozen_spatial_quadrature

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddFrozenSpatialQuadrature
