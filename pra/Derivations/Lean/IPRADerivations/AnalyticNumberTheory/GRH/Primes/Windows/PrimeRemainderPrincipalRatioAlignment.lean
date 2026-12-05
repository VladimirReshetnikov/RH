import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalSlopeAlignment
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! On the original rational pole collar, the regularized principal
logarithmic derivative is the simple pole minus the actual raw moment ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRatioAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_numerator_norm radius_represents)
open GaussianExponentialReference (unit_monotone)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalPoleAlgebra (logarithmic_pole_split)
open PrimeRemainderPrincipalPrefixStep (logHead)
open PrimeRemainderPrincipalRealDerivative (derivative)
open PrimeRemainderPrincipalRealLogDerivative (collarScale logDerivative poleDenominator report_floor value)
open PrimeRemainderPrincipalSlopeAlignment (bareCutoff phaseFloor report_against_raw_slope stageFloor weightFloor)
open PrincipalRightUniformDerivative (derivativeCap innerNumerator scheduled_derivative_bounded)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorCommonRowError (rawHead)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawFloor (q : PTm n) : PTm n := two*poleDenominator q

def quotientBudget (q J : PTm n) : PTm n :=
  rawFloor q+derivativeCap q J*(rawFloor q*poleDenominator q)

def workingPrecision (r q J : PTm n) : PTm n := r+binaryLength (quotientBudget q J)

/-- The reciprocal of the positive pole displacement has unit floor. -/
private theorem inverse_pole_floor (b g : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (hgb : Γ ⊢[PRAAx] le g b) : Γ ⊢[PRAAx] lower (radiusPoint b g) one one :=
  lower_from_representation _ _ _ _ _ hg (le_refl _) (radius_represents b g hg)
    (le_congr (by ipra_ring) (((congrMul (one_mul one) (.eqRefl _)).eqTrans (one_mul _)).eqTrans (radius_numerator_norm b)).eqSymm (Common.mul_le_mul hgb hgb))

/-- On every variable positive rational inside the original collar, the
same computed finite value and first moment give the regularized report
ratio to any requested dyadic precision. The finite bare denominator
also has a positive floor uniform in the query and observation clocks. -/
theorem report_against_raw_ratio (r q J u p K b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g)
    (hNear : Γ ⊢[PRAAx] le (collarScale q J*g) b)
    (hu : Γ ⊢[PRAAx] le (stageFloor (workingPrecision r q J) q J b g) u)
    (hp : Γ ⊢[PRAAx] le (phaseFloor (workingPrecision r q J) q J b g) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor (workingPrecision r q J) q J b g p) K) :
    let X := bareCutoff (workingPrecision r q J) q J b
    let W := rawHead X q K p (b+g) b zero zero b
    let M := logHead X q K p (b+g) b zero zero b
    Γ ⊢[PRAAx] lower W one (rawFloor q) ⋏
      distanceBounded (logDerivative q J (reportStage q J u) (b+g) b)
        (qsub (radiusPoint b g) (quotient M W)) one (unit r) := by
  intro X W M
  let a := b+g
  let x := radiusPoint g b
  let v := radiusPoint b g
  let h := workingPrecision r q J
  let B := poleDenominator q
  let H := rawFloor q
  let C := derivativeCap q J
  let T := quotientBudget q J
  let U := unit h
  let k := reportStage q J u
  let y := value q J k a b
  let z := derivative q J k b a
  let Y := qmul x W
  let Z := qsub W (qmul x M)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ Common.one_le_two hB
  have hU : Γ ⊢[PRAAx] le one U := unit_positive h
  have hgb : Γ ⊢[PRAAx] le g b :=
    le_trans (le_congr (one_mul g) (.eqRefl _)
      (mul_le_mul_right g (positive_product _ _ hB (Common.one_le_succ _)))) hNear
  have h3 : Γ ⊢[PRAAx] le a (num 3*b) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left b hgb))
      (mul_le_mul_right b (le_succ_self two))
  have h4 : Γ ⊢[PRAAx] le a (num 4*b) := le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have original : Γ ⊢[PRAAx] lower y one B := report_floor q J u b g hq hb h4 hNear
  have samples := report_against_raw_slope h q J u p K b g hq hb hg h3 hu hp hK
  have unitPay : Γ ⊢[PRAAx] le (T*unit r) U :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add two r (binaryLength T)).eqSymm)
      (mul_le_mul_right (unit r) (binary_length_correct T).andE₁)
  have floorPay : Γ ⊢[PRAAx] le H U :=
    le_trans (le_add_right _ _) (le_trans (le_congr (Common.mul_one_right T) (.eqRefl _)
      (mul_le_mul_left T (unit_positive r))) unitPay)
  have model : Γ ⊢[PRAAx] lower Y one H :=
    lower_after_relative_error y Y one B one hB (le_refl _) original
      (distance_radius_mono y Y one U (one*one) H hU hH
        (le_congr (one_mul H).eqSymm ((congrMul (one_mul one) (.eqRefl _)).eqTrans (one_mul U)).eqSymm floorPay) samples.andE₁)
  have W_can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical W := sum_canonical _ _ _
  have unlock : Γ ⊢[PRAAx] qmul v Y ≐ W := qmul_roundtrip v x W (inverse_radius g b hg hb) W_can
  have W_floor : Γ ⊢[PRAAx] lower W one H :=
    lower_congr unlock (one_mul one) (one_mul H)
      (product_lower v Y one one one H (le_refl _) hH (inverse_pole_floor b g hg hgb) model)
  have cap : Γ ⊢[PRAAx] bounded z C one :=
    scheduled_derivative_bounded q J k (centeredVertex J b zero a zero) hq
      (centered_vertex_three_eighths_gap J b zero a zero hb
        (le_trans (le_add_right b g) (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two)))
        h4 (zero_le _) (zero_le _))
  have close := quotient_distance Z z Y y one one H B C U hH hB hU model original cap
    (distance_symmetric _ _ _ _ hU samples.andE₂) (distance_symmetric _ _ _ _ hU samples.andE₁)
  have numerator : Γ ⊢[PRAAx] Z ≐ GaussianRationalHorner.qadd W (qmul x (GaussianRationalMetric.qnegative M)) :=
    qadd_congr (.eqRefl W) ((negative_congr (qmul_commutative x M)).eqTrans
      ((negative_product M x).eqTrans (qmul_commutative (GaussianRationalMetric.qnegative M) x)))
  have modelRead : Γ ⊢[PRAAx] quotient Z Y ≐ qsub v (quotient M W) :=
    (qmul_congr numerator (.eqRefl _)).eqTrans (logarithmic_pole_split g b W M H hg hb hH W_floor)
  have paid : Γ ⊢[PRAAx] le ((one*H+C*(H*B*one))*unit r) (one*U) :=
    le_congr (by dsimp only [T,quotientBudget,H,B,C]; ipra_ring) (one_mul U).eqSymm unitPay
  have fit := distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r) paid close
  exact .andI W_floor (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) modelRead (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (unit_positive r) fit))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRatioAlignment
