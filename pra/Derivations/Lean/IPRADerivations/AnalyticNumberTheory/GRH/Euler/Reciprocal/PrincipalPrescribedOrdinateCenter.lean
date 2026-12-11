import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerOrdinateMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedCofinalComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalNonzeroOrdinateCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedNearOneVertex
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! On each nonzero ordinate band, a numerical precision payment gives a
lower bound at the original counted Taylor degree and its neighboring
reported abscissas. All auxiliary Dirichlet and Euler clocks are computed
after the prescribed degree has been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrescribedOrdinateCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_scale)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul qadd qmul_canonical)
open GaussianRationalLowerBounds (lower product_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr qadd_sub_cancel)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open GaussianExponentialReference (unit_monotone)
open PrincipalPoleOrdinateFloor (height refined_floor_at)
open PrincipalNonzeroOrdinateUpper (box)
open PrincipalRightUniformDerivative (valueCap)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (q J R : PTm n) := R*(num 4+(one+(one+valueCap q J)))
def denominator (q J H R : PTm n) :=
  PrincipalEulerOrdinateMargin.compactStepDen q (two*H) H R (numerator q J R)

private theorem doubled_height (S H j : PTm n) :
    Γ ⊢[PRAAx] height (two*j) (S*(two*H)) ≐ two*height j (S*H) :=
  (zabs_congr (v := ZT.ofNat two*(⟨j,S*H⟩ : ZT n)) (by
    rw [ZT.toZ_mul,ZT.toZ_ofNat]
    dsimp only [ZT.toZ]
    ipra_simps
    ring)).eqTrans (zabs_scale _ _)

private theorem anchor_height (J H : PTm n) (h : Γ ⊢[PRAAx] le H (J+num 12)) :
    Γ ⊢[PRAAx] le (H+num 4) (anchor J) := by
  let x := J+num 12
  ipra_le! with [h, mul_le_mul_right x (by ipra_pos : Γ ⊢[PRAAx] le one x),
    QuarticTaylorBudgets.anchor_eq_square J] using [x]

/-- A single integer payment puts the nonzero-ordinate principal floor
at the exact stored Taylor degree from the original counted report. -/
theorem center_lower_extended (q J L H S j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12))
    (hn : Γ ⊢[PRAAx] le S (R*height j (S*H)))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J * denominator q J H R)
      (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (principalValue q J (prescribedStage q J L) (centeredVertex J S H S j))
      (num 4) (denominator q J H R) := by
  let k := prescribedStage q J L
  let A := anchor J
  let B := box H
  let C := numerator q J R
  let E := denominator q J H R
  let T := S*E
  let a := T+S
  let u := j*E
  let v := T*H
  let z := centeredQuery J a T u v T
  let M := PrincipalEulerOrdinateMargin.factorialCutoff E
  let s := binaryLength (two*E)
  let Y := PrincipalFactorialEulerAccuracy.length (num 14) M E+unit (s*E)
  let steps := binaryLength Y
  let t := PrincipalPrescribedCofinalComparison.shell q J L
  let X := PrincipalPrescribedCofinalComparison.length q J L steps
  let p := PrincipalEulerOrdinateMargin.phaseFloor X M q E+(PrincipalPrescribedCofinalComparison.phaseFloor q J L steps a T u v T+num 7)
  let K := PrincipalEulerOrdinateMargin.weightFloor X M q (two*H) H S j E p+PrincipalPrescribedCofinalComparison.weightFloor q J L p T
  let W := rawHead X q K p a T u v T
  let F := regularizingFactor A z
  let U := rawCorrected X q K p a T u v T A z
  let P := qmul W F
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos
  have half : Γ ⊢[PRAAx] le T (two*a) :=
    le_trans (le_add_right T S) (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have right : Γ ⊢[PRAAx] le a (num 4*T) := by ipra_le! with [mul_le_mul_left S hE] using [a, T]
  have ord : Γ ⊢[PRAAx] le u (two*(T*H)) := by ipra_le! with [mul_le_mul_right E hj] using [u, T]
  have phase := vertex_ordinate_bound T H u hT ord
  have cancel := GaussianDeterminantSignTransport.negative_involution (ordinate u v T)
    (GaussianRationalHorner.ofGaussian_canonical (ComplexPhase.numerator u v) T hT)
  have imag : Γ ⊢[PRAAx] bounded (ordinate u v T) H one := bound_congr cancel (.eqRefl _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (RawCharacterNamedRationalPower.weightCoordinate a T) (num 4) one := by
    ipra_radius_mono radius_bounded a T hT with [right]
  have coord : Γ ⊢[PRAAx] bounded (coordinate a T u v T) B one := bounded_sum_one real imag
  have hh := anchor_height J H hH
  have phaseA := bounded_radius_mono_one (by ipra_le! with [hh] using [A] : Γ ⊢[PRAAx] le H A) phase
  have coordA := bounded_radius_mono_one (by ipra_le! with [hh] using [B, box, A] : Γ ⊢[PRAAx] le B A) coord
  have quarter := bound_congr (query_eq_vertex J T H a u hT).eqSymm (PrincipalTaylorActiveAgreement.quarter_numerator J) (.eqRefl _)
    (PrincipalTaylorActiveRadius.centered_vertex_quarter_gap_extended J T H a u hT half right
      (by ipra_le! with [ord]) hH)
  have xs : Γ ⊢[PRAAx] le Y X := le_trans (binary_length_correct Y).andE₁ (le_trans
    (unit_monotone (by ipra_le! : Γ ⊢[PRAAx] le steps (two*(t+steps))))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*(t+steps))) hq)))
  have cmp := PrincipalPrescribedCofinalComparison.against_prescribed q J L steps K p a T u v T hq hL hT hT
    (le_add_right _ _) phaseA coordA quarter (le_trans (le_add_right _ _) (le_add_left _ _)) (le_add_left _ _)
  have hz : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*H))) := by
    ipra_le! with [hn, congrMul (.eqRefl R) (doubled_height S H j)]
  have head := PrincipalEulerOrdinateMargin.compact_head_lower X p K q (two*H) H S j R C hq hS hR hj (le_add_right _ _) hz
    (le_trans (le_add_right _ _) xs) (le_add_right _ _) (le_add_right _ _)
  have raw := product_lower W F C E one R hE hR head (refined_floor_at J a S H j E R hS hE hR hn)
  have high : Γ ⊢[PRAAx] lower P (num 4+(one+(one+valueCap q J))) E := PrincipalRawPoleSample.lower_weaken _ _ _ _ _ hE
    (by ipra_pos) (by ipra_le! using [C, numerator]) raw
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E a T :=
    .andI (le_add_right _ _) (by ipra_le! using [T, a])
  have small := PrincipalDyadicPoleCorrection.boundary_small X q K p a T u v T E s hq
    (le_trans (le_add_left _ _) (le_add_left _ _)) hT hT gap (le_trans (le_add_left _ _) xs)
  let e := radiusPoint (monus A one) one
  have add : Γ ⊢[PRAAx] P ≐ qadd (qmul e W) (qmul z W) :=
    (GaussianRationalCoefficientScaling.qmul_add W e z).eqTrans
      (qadd_congr (GaussianRationalPowerAlgebra.qmul_commutative W e) (GaussianRationalPowerAlgebra.qmul_commutative W z))
  have edge : Γ ⊢[PRAAx] distanceBounded U P two (unit s) :=
    bound_congr ((qsub_congr (.eqRefl U) add).eqTrans (qadd_sub_cancel _ _ (qmul_canonical _ _))).eqSymm (.eqRefl _) (.eqRefl _) small
  have smallEdge : Γ ⊢[PRAAx] distanceBounded P U one E := by
    ipra_radius_mono edge with [(binary_length_correct (two*E)).andE₁]
  have smallTaylor : Γ ⊢[PRAAx] distanceBounded U (principalValue q J k z) one E := by
    ipra_radius_mono cmp with [pay]
  have shift := PrincipalNonzeroOrdinateCenter.shifted_value_extended q J k H S j E hq hS hE hj hH
  have near : Γ ⊢[PRAAx] distanceBounded P (principalValue q J k (centeredVertex J S H S j))
      (one+(one+valueCap q J)) E := by
    ipra_metric_chain [smallEdge, smallTaylor, shift]
  exact lower_after_error _ _ (num 4) (one+(one+valueCap q J)) E (le_add_right _ _) hE high near

theorem center_lower (q J L H S j R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hn : Γ ⊢[PRAAx] le S (R*height j (S*H)))
    (pay : Γ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J * denominator q J H R)
      (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (principalValue q J (prescribedStage q J L) (centeredVertex J S H S j))
      (num 4) (denominator q J H R) :=
  center_lower_extended q J L H S j R hq hL hS hR hj (by ipra_le! with [hH]) hn pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrescribedOrdinateCenter
