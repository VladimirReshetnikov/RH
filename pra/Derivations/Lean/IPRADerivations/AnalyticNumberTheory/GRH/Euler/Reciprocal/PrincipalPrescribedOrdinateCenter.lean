import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerOrdinateMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedCofinalComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalNonzeroOrdinateCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedNearOneVertex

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
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalHorner (canonical canonical_pair qmul qadd qmul_canonical positive_product)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRationalLowerBounds (lower product_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr qadd_sub_cancel)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalNormalForm (normalize_well_formed)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalTaylorRawTerminalAgreement (outerCutoff phaseClock weightClockAtStage)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open GaussianExponentialReference (unit_monotone)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open PrincipalTaylorPoleCorrection (boundaryValue)
open PrincipalPoleOrdinateFloor (height refined_floor_at)
open PrincipalNonzeroOrdinateUpper (box ambient)
open PrincipalRightUniformDerivative (valueCap)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RightGridVertexTranslation (centered_vertex_inner_disk)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open GeneratedVertexNormSamples (principalValue)
open ComplexQuarticVariation (weightedPhase)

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
  have hx : Γ ⊢[PRAAx] le one x := le_trans (Common.one_le_succ _) (le_add_left (num 12) J)
  have sq := le_congr (one_mul x) (.eqRefl _) (mul_le_mul_right x hx)
  have twice : Γ ⊢[PRAAx] le (H+num 4) (two*x) := by
    dsimp only [x]
    ipra_le sl h + sl (zero_le J) + 8
  have grow : Γ ⊢[PRAAx] le (two*(x*x)) (num 1024*(x*x)) :=
    mul_le_mul_right (x*x) (le_of_eq_add (d := num 1022) (by ipra_ring))
  exact le_trans twice (le_trans (mul_le_mul_left two sq)
    (le_congr (.eqRefl _) (QuarticTaylorBudgets.anchor_eq_square J).eqSymm grow))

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
  let V := boundaryValue q X (weightedPhase K p a T u v T X)
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hT := positive_product _ _ hS hE
  have sup : Γ ⊢[PRAAx] le S T := le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hE)
  have half : Γ ⊢[PRAAx] le T (two*a) := by dsimp only [a]; ipra_le sl (zero_le T)+2*sl (zero_le S)
  have right : Γ ⊢[PRAAx] le a (num 4*T) := by dsimp only [a]; ipra_le sl sup+2*sl (zero_le T)
  have ord : Γ ⊢[PRAAx] le u (two*(T*H)) := le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (mul_le_mul_right E hj)
  have phase := vertex_ordinate_bound T H u hT ord
  have cancel := GaussianDeterminantSignTransport.negative_involution (ordinate u v T)
    (GaussianRationalHorner.ofGaussian_canonical (ComplexPhase.numerator u v) T hT)
  have imag : Γ ⊢[PRAAx] bounded (ordinate u v T) H one := bound_congr cancel (.eqRefl _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (RawCharacterNamedRationalPower.weightCoordinate a T) (num 4) one :=
    bounded_radius_mono _ a T (num 4) one hT (le_refl one)
      (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) right) (radius_bounded a T hT)
  have coord : Γ ⊢[PRAAx] bounded (coordinate a T u v T) B one := bounded_sum_one real imag
  have hh := anchor_height J H hH
  have phaseA := bounded_radius_mono_one (le_trans (le_add_right H _) hh) phase
  have coordA := bounded_radius_mono_one (le_congr (add_comm H (num 4)) (.eqRefl A) hh) coord
  have quarter := bound_congr (query_eq_vertex J T H a u hT).eqSymm (PrincipalTaylorActiveAgreement.quarter_numerator J) (.eqRefl _)
    (PrincipalTaylorActiveRadius.centered_vertex_quarter_gap_extended J T H a u hT half right
      (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm T H)) ord) hH)
  have xs : Γ ⊢[PRAAx] le Y X := le_trans (binary_length_correct Y).andE₁ (le_trans
    (unit_monotone (by change _ ⊢[PRAAx] le steps (two*(t+steps)); ipra_le 2*sl (zero_le t)+sl (zero_le steps)))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*(t+steps))) hq)))
  have cmp := PrincipalPrescribedCofinalComparison.against_prescribed q J L steps K p a T u v T hq hL hT hT
    (le_add_right _ _) phaseA coordA quarter (le_trans (le_add_right _ _) (le_add_left _ _)) (le_add_left _ _)
  have hz : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*H))) := le_congr (.eqRefl _)
    (congrMul (.eqRefl R) (doubled_height S H j).eqSymm) (le_trans hn (mul_le_mul_left R
      (le_of_eq_add (d := height j (S*H)) (by ipra_ring))))
  have head := PrincipalEulerOrdinateMargin.compact_head_lower X p K q (two*H) H S j R C hq hS hR hj (le_add_right _ _) hz
    (le_trans (le_add_right _ _) xs) (le_add_right _ _) (le_add_right _ _)
  have raw := product_lower W F C E one R hE hR head (refined_floor_at J a S H j E R hS hE hR hn)
  have high : Γ ⊢[PRAAx] lower P (num 4+(one+(one+valueCap q J))) E := PrincipalRawPoleSample.lower_weaken _ _ _ _ _ hE
    (positive_product _ _ hE hR) (le_of_eq_add (d := zero) (by dsimp only [C,numerator]; ipra_ring)) raw
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E a T :=
    .andI (le_add_right _ _) (le_of_eq_add (d := zero) (by dsimp only [T,a]; ipra_ring))
  have small := PrincipalDyadicPoleCorrection.boundary_small X q K p a T u v T E s hq
    (le_trans (le_add_left _ _) (le_add_left _ _)) hT hT gap (le_trans (le_add_left _ _) xs)
  let e := radiusPoint (monus A one) one
  have add : Γ ⊢[PRAAx] P ≐ qadd (qmul e W) (qmul z W) :=
    (GaussianRationalCoefficientScaling.qmul_add W e z).eqTrans
      (qadd_congr (GaussianRationalPowerAlgebra.qmul_commutative W e) (GaussianRationalPowerAlgebra.qmul_commutative W z))
  have edge : Γ ⊢[PRAAx] distanceBounded U P two (unit s) :=
    bound_congr ((qsub_congr (.eqRefl U) add).eqTrans (qadd_sub_cancel _ _ (qmul_canonical _ _))).eqSymm (.eqRefl _) (.eqRefl _) small
  have smallEdge := distance_radius_mono _ _ two (unit s) one E (unit_positive s) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct (two*E)).andE₁)
    (distance_symmetric U P two (unit s) (unit_positive s) edge)
  have smallTaylor := distance_radius_mono _ _ _ _ one E (unit_positive k) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm pay) cmp
  have shift := PrincipalNonzeroOrdinateCenter.shifted_value_extended q J k H S j E hq hS hE hj hH
  have near := distance_triangle_same P U _ one (one+valueCap q J) E hE smallEdge
    (distance_triangle_same U (principalValue q J k z) _ one (valueCap q J) E hE smallTaylor shift)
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
  center_lower_extended q J L H S j R hq hL hS hR hj (le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring))) hn pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrescribedOrdinateCenter
