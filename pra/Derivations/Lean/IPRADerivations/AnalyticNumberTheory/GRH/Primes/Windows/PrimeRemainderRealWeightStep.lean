import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealWeightDifference

/-! Quantitative first-order real increments of original root weights
at a variable base rational argument. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealWeightStep

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weight weight_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (cross_data_congr cross_diagonal_at)
open GaussianNamedSmallPerturbationTransport (product_at productClock)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical positive_product qadd qmul qmul_canonical ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr qone)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianReconstructionRoots (distance_triangle norm_from_distance)
open PrincipalRightRealLogStep (logStep real_step_linear_later)
open RawCharacterNamedAnchorExponential (nameF data exponential_add)
open RawCharacterNamedRationalPower (weightCoordinate weightSample)
open RawCharacterRealWeightAgreement (rawClock raw_weight_against_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Refine a/b by the independent positive real increment 1/D. -/
theorem coordinate_shift (a b D : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qadd (weightCoordinate a b) (radiusPoint one D) ≐
      weightCoordinate (a*D+b) (b*D) := by
  have base := radius_rescale a b D hb hD
  have step : Γ ⊢[PRAAx] radiusPoint one D ≐ radiusPoint b (b*D) :=
    (radius_rescale one D b hD hb).eqSymm.eqTrans (radius_congr (one_mul b) (mul_comm D b))
  exact (qadd_congr base.eqSymm step).eqTrans (radius_add_same _ _ _ (positive_product _ _ hb hD))

def weightFloor (p b D : PTm n) : PTm n :=
  rawClock p b+rawClock p D+rawClock p (b*D)

private def stepClock (p N a b D : PTm n) : PTm n :=
  productClock nameF nameF (data N (weightCoordinate a b)) (data N (radiusPoint one D)) p

private theorem product_weights (K p N a b D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K) :
    Γ ⊢[PRAAx] distanceBounded (weight K (a*D+b) (b*D) N)
      (qmul (weight K a b N) (weightSample (stepClock p N a b D) N one D)) (num 17) (unit p) := by
  let x := weightCoordinate a b
  let y := radiusPoint one D
  let z := weightCoordinate (a*D+b) (b*D)
  let U := unit p
  let E := stepClock p N a b D
  let W := weight K a b N
  let w := weightSample E N a b
  let l := weightSample E N one D
  let c := weight K one D N
  have hU := unit_positive (Γ := Γ) p
  have he : Γ ⊢[PRAAx] le p E := le_add_right _ _
  have hT := positive_product (Γ := Γ) _ _ hb hD
  have hK₀ : Γ ⊢[PRAAx] le (rawClock p b) K :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) hK)
  have hK₁ : Γ ⊢[PRAAx] le (rawClock p D) K :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _) hK)
  have hK₂ : Γ ⊢[PRAAx] le (rawClock p (b*D)) K := le_trans (le_add_left _ _) hK
  have actual : Γ ⊢[PRAAx] data N (qadd x y) ≐ data N z := by
    ipra_congr (data (var 0) (var 1) : PTm 2) with [.eqRefl N,coordinate_shift a b D hb hD]
  have cross := cross_data_congr _ _ _ _ _ _ (.eqRefl _) actual (exponential_add N x y hN)
  have read := product_at (Γ := Γ) nameF nameF (data N x) (data N y) p
  have matchProd : Γ ⊢[PRAAx] distanceBounded (ap2 nameF p (data N z)) (qmul w l) two U :=
    distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
      (distance_symmetric _ _ _ _ hU (cross_diagonal_at p cross))
  have first := distance_triangle_same _ _ _ _ _ _ hU
    (raw_weight_against_later p p K N (a*D+b) (b*D) hN hT (le_refl _) hK₂) matchProd
  have near := raw_weight_against_later p E K N one D hN hD he hK₁
  have cBound : Γ ⊢[PRAAx] bounded c one one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl _)
      (le_congr (by ipra_ring) (one_mul _).eqSymm (rw_le K one D N)) (weight_bound K one D N)
  have fixed := distance_radius_mono_den (le_refl one) hU (distance_symmetric _ _ _ _ hU near)
  have lBound : Γ ⊢[PRAAx] bounded l (num 4) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
      (norm_from_distance l c (num 3) one one one (le_refl _) (le_refl _) fixed cBound)
  have base := distance_symmetric _ _ _ _ hU (raw_weight_against_later p E K N a b hN hb he hK₀)
  have moved := distance_congr (qmul_commutative l w) (qmul_commutative l W) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hU lBound base)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU first moved)

/-- The error retains the original base-weight decay (1/P) in the
quadratic term. The separate clock error can be made arbitrarily small. -/
theorem weight_step (K p N a b D B P : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K)
    (hP : Γ ⊢[PRAAx] le one P) (hw : Γ ⊢[PRAAx] bounded (weight K a b N) one P) :
    let U := unit p
    let H := P*(D*D*U)
    Γ ⊢[PRAAx] distanceBounded (qsub (weight K (a*D+b) (b*D) N) (weight K a b N))
      (qmul (weight K a b N) (logStep p N D))
      (num 17*H+((B*B)*U+num 14*(D*D))*U) (U*H) := by
  intro U H
  let W := weight K a b N
  let L := weightSample (stepClock p N a b D) N one D
  let Q := logStep p N D
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hDD := positive_product _ _ hD hD
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ hP (positive_product _ _ hDD hU)
  have linear := real_step_linear_later p (stepClock p N a b D) N D B hN hD hB hBD (le_add_right _ _)
  have multiplied := distance_mul_left hP (positive_product _ _ hDD hU) hw linear
  have expansion := (qmul_add (Γ := Γ) W qone Q).eqTrans
    (qadd_congr (qmul_one_right W (ofGaussian_canonical _ _ (unit_positive K))) (.eqRefl _))
  have first := product_weights K p N a b D hN hb hD hK
  have second := distance_congr (.eqRefl _) expansion (one_mul _) (.eqRefl _) multiplied
  have combined := distance_triangle _ _ _ _ _ _ _ hU hH first second
  have can : Γ ⊢[PRAAx] canonical (qmul W Q) := qmul_canonical _ _
  exact distance_congr (.eqRefl _) (qadd_sub_cancel W (qmul W Q) can)
    (by ipra_ring) (.eqRefl _)
    (distance_difference_same _ _ _ _ _ _ _ (positive_product _ _ hU hH) combined
      (distance_refl_zero W (U*H) (positive_product _ _ hU hH)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRealWeightStep
