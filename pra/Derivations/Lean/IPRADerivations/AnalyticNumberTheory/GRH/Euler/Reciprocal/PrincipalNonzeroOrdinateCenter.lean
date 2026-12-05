import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerOrdinateMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorStageWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedNearOneVertex

/-! A nonzero signed ordinate gives a quantitative lower bound for all
sufficiently late original pole-corrected principal Taylor values at
real part one. The horizontal displacement and all comparison clocks
are computed separately from the original mesh denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNonzeroOrdinateCenter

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
open PrincipalTaylorStageWindow (paddedRadius window)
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

def numerator (q J R : PTm n) := R*(two+(one+valueCap q J))
def stepDen (q J H R : PTm n) := PrincipalEulerOrdinateMargin.stepDen q (two*H) H R (numerator q J R)
def cost (q J H : PTm n) :=
  let A := anchor J
  PrincipalTaylorRawTerminalAgreement.cost q H (monus A one+A) (box H) A
def precision (q J H R : PTm n) := binaryLength ((two+cost q J H)*stepDen q J H R)
def firstStage (q J H R : PTm n) := succ (RetainedLocalComparisonSchedule.degreeStage q J (precision q J H R) (ambient H))

private theorem doubled_height (S H j : PTm n) :
    Γ ⊢[PRAAx] height (two*j) (S*(two*H)) ≐ two*height j (S*H) :=
  (zabs_congr (v := ZT.ofNat two*(⟨j,S*H⟩ : ZT n)) (by
    rw [ZT.toZ_mul,ZT.toZ_ofNat]
    dsimp only [ZT.toZ]
    ipra_simps
    ring)).eqTrans (zabs_scale _ _)

private theorem vertex_canonical (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (centeredVertex J S H i j) :=
  canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)

/-- Moving the real part by 1/E at a fixed signed mesh ordinate costs at
most the stage-independent principal Taylor Lipschitz numerator. -/
theorem shifted_value_extended (q J k H S j E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 12)) :
    let T := S*E
    Γ ⊢[PRAAx] distanceBounded (principalValue q J k (centeredQuery J (T+S) T (j*E) (T*H) T))
      (principalValue q J k (centeredVertex J S H S j)) (valueCap q J) E := by
  intro T
  let w := centeredVertex J T H (T+S) (j*E)
  let z := centeredVertex J S H S j
  have hT := positive_product _ _ hS hE
  have hST : Γ ⊢[PRAAx] le S T := le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hE)
  have ord : Γ ⊢[PRAAx] le j (two*(H*S)) := le_congr (.eqRefl _) (by ipra_ring) hj
  have scaled : Γ ⊢[PRAAx] le (j*E) (two*(H*T)) := le_congr (.eqRefl (j*E)) (by dsimp only [T]; ipra_ring)
    (mul_le_mul_right E hj)
  have inZ := PrincipalTaylorActiveRadius.centered_vertex_three_eighths_gap_extended J S H S j hS
    (le_of_eq_add (d := S) (by ipra_ring)) (le_of_eq_add (d := num 3*S) (by ipra_ring)) ord hH
  have inW := PrincipalTaylorActiveRadius.centered_vertex_three_eighths_gap_extended J T H (T+S) (j*E) hT
    (by ipra_le sl (zero_le T) + 2*sl (zero_le S)) (by ipra_le sl hST + 2*sl (zero_le T)) scaled hH
  have refined := ChangedLevelGridMesh.centered_vertex_scale (Γ := Γ) J S H S j E hS hE
  have near : Γ ⊢[PRAAx] distanceBounded w z one E := distance_congr (.eqRefl _) refined.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ S T one E hT hE (le_congr (.eqRefl _) (one_mul T).eqSymm (le_refl T))
      (RetainedNearOneVertex.abscissa_distance J T H T (j*E) S hT))
  have d := PrincipalRightUniformDerivative.scheduled_distance q J k z w E hq inZ inW
    (vertex_canonical _ _ _ _ _ hS) (vertex_canonical _ _ _ _ _ hT) hE near
  exact distance_congr (evaluate_congr (PrincipalTaylorScheduledTable.scheduled_table_at q J k)
    (query_eq_vertex J T H (T+S) (j*E) hT)).eqSymm
    (evaluate_congr (PrincipalTaylorScheduledTable.scheduled_table_at q J k) (.eqRefl z)).eqSymm
    (.eqRefl _) (.eqRefl _) d

theorem shifted_value (q J k H S j E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let T := S*E
    Γ ⊢[PRAAx] distanceBounded (principalValue q J k (centeredQuery J (T+S) T (j*E) (T*H) T))
      (principalValue q J k (centeredVertex J S H S j)) (valueCap q J) E :=
  shifted_value_extended q J k H S j E hq hS hE hj (le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring)))

/-- The inverse-height bound R may be chosen once for a whole ordinate
band. Both the resulting margin and its Taylor stage floor are independent
of the original mesh denominator S. -/
theorem center_lower (q J H S j R k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hR : Γ ⊢[PRAAx] le one R)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hn : Γ ⊢[PRAAx] le S (R*height j (S*H))) (hk : Γ ⊢[PRAAx] le (firstStage q J H R) k) :
    Γ ⊢[PRAAx] lower (principalValue q J k (centeredVertex J S H S j)) two (stepDen q J H R) := by
  let L := numerator q J R
  let E := stepDen q J H R
  let T := S*E
  let M := PrincipalEulerOrdinateMargin.factorialCutoff E
  let s := precision q J H R
  let Z := paddedRadius q J s (ambient H) k
  let A := anchor J
  let a := T+S
  let u := j*E
  let v := T*H
  let b := box H
  let z := centeredQuery J a T u v T
  let X := PrincipalFactorialEulerAccuracy.length (num 14) M E+(outerCutoff q J s Z+unit (s*E))
  let p := PrincipalEulerOrdinateMargin.phaseFloor X M q E+(phaseClock X q J s Z b a T u v T+num 7)
  let K := PrincipalEulerOrdinateMargin.weightFloor X M q (two*H) H S j E p+weightClockAtStage q J s Z k p T
  let W := rawHead X q K p a T u v T
  let F := regularizingFactor A z
  let U := rawCorrected X q K p a T u v T A z
  let P := qmul W F
  let V := boundaryValue q X (weightedPhase K p a T u v T X)
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hT := positive_product _ _ hS hE
  have sup : Γ ⊢[PRAAx] le S T := le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hE)
  have left : Γ ⊢[PRAAx] le T (num 32*a) := by dsimp only [a]; ipra_le 31*sl (zero_le T)+32*sl (zero_le S)
  have right : Γ ⊢[PRAAx] le a (num 4*T) := by dsimp only [a]; ipra_le sl sup+2*sl (zero_le T)
  have ord : Γ ⊢[PRAAx] le u (two*(T*H)) := le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (mul_le_mul_right E hj)
  have win := window q J s (ambient H) k hk
  have phase := vertex_ordinate_bound T H u hT ord
  have cancel := GaussianDeterminantSignTransport.negative_involution (ordinate u v T)
    (GaussianRationalHorner.ofGaussian_canonical (ComplexPhase.numerator u v) T hT)
  have imag : Γ ⊢[PRAAx] bounded (ordinate u v T) H one := bound_congr cancel (.eqRefl _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (RawCharacterNamedRationalPower.weightCoordinate a T) (num 4) one :=
    bounded_radius_mono _ a T (num 4) one hT (le_refl one)
      (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) right) (radius_bounded a T hT)
  have coord : Γ ⊢[PRAAx] bounded (coordinate a T u v T) b one := bounded_sum_one real imag
  have disk := bound_congr (query_eq_vertex J T H a u hT).eqSymm (.eqRefl _) (.eqRefl _)
    (equivalent_inner_radius J _ (centered_vertex_inner_disk J T H a u hT left right
      (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm T H)) ord) hH))
  have cmp := PrincipalTaylorRawTerminalAgreement.against_stage X q J s Z H b k a T u v T K p hq hT hT left phase coord disk
    win.andE₂.andE₁ win.andE₂.andE₂ (le_trans (le_add_right _ _) win.andE₁) (le_trans (le_add_left _ _) win.andE₁)
    (le_trans (le_add_right _ _) (le_add_left _ _)) (le_trans (le_add_right _ _) (le_add_left _ _)) (le_add_left _ _)
  have hz : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*H))) := le_congr (.eqRefl _)
    (congrMul (.eqRefl R) (doubled_height S H j).eqSymm) (le_trans hn (mul_le_mul_left R
      (le_of_eq_add (d := height j (S*H)) (by ipra_ring))))
  have head := PrincipalEulerOrdinateMargin.head_lower X p K q (two*H) H S j R L hq hS hR hj (le_add_right _ _) hz
    (le_add_right _ _) (le_add_right _ _) (le_add_right _ _)
  have raw := product_lower W F L E one R hE hR head (refined_floor_at J a S H j E R hS hE hR hn)
  have high : Γ ⊢[PRAAx] lower P (two+(one+valueCap q J)) E := PrincipalRawPoleSample.lower_weaken _ _ _ _ _ hE
    (positive_product _ _ hE hR) (le_of_eq_add (d := zero) (by dsimp only [L,numerator]; ipra_ring)) raw
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E a T :=
    .andI (le_add_right _ _) (le_of_eq_add (d := zero) (by dsimp only [T,a]; ipra_ring))
  have small := PrincipalDyadicPoleCorrection.boundary_small X q K p a T u v T E s hq
    (le_trans (le_add_left _ _) (le_add_left _ _)) hT hT gap (le_trans (le_add_left _ _) (le_add_left _ _))
  let e := radiusPoint (monus A one) one
  have add : Γ ⊢[PRAAx] P ≐ qadd (qmul e W) (qmul z W) :=
    (GaussianRationalCoefficientScaling.qmul_add W e z).eqTrans
      (qadd_congr (GaussianRationalPowerAlgebra.qmul_commutative W e) (GaussianRationalPowerAlgebra.qmul_commutative W z))
  have edge : Γ ⊢[PRAAx] distanceBounded U P two (unit s) :=
    bound_congr ((qsub_congr (.eqRefl U) add).eqTrans (qadd_sub_cancel _ _ (qmul_canonical _ _))).eqSymm (.eqRefl _) (.eqRefl _) small
  have both := distance_triangle_same P U (principalValue q J k z) two (cost q J H) (unit s) (unit_positive s)
    (distance_symmetric _ _ _ _ (unit_positive s) edge) cmp
  have paid : Γ ⊢[PRAAx] distanceBounded P (principalValue q J k z) one E := distance_radius_mono _ _ _ _ _ E
    (unit_positive s) hE (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct _).andE₁) both
  have near := distance_triangle_same _ (principalValue q J k z) _ one (valueCap q J) E hE paid (shifted_value q J k H S j E hq hS hE hj hH)
  exact lower_after_error _ _ two (one+valueCap q J) E (le_add_right _ _) hE high near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNonzeroOrdinateCenter
