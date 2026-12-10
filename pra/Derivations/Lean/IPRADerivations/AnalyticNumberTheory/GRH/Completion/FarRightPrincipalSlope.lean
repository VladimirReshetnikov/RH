import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalSlope

/-!
# The derivative of the pole-corrected principal source at vertices far from the pole

`PrimeWindowTowerPrincipalSlope.derivative_against_raw_slope_at` compares the Horner derivative
`G'(z)` of the scheduled Taylor table `source q J k` of `G(s) = (s − 1)·L(s, χ₀)` at a vertex
`z = centeredVertex J b H a j` with `W − (z − c)·M`, where `W = rawHead X …` is the literal
principal prefix `Σ_{t ≤ X} χ₀(t)·t^{-s}`, `M = logHead X …` is `Σ_{t ≤ X} χ₀(t)·log t·t^{-s}` and `c` is
the coordinate of `s = 1`. It is stated for `|z − c| ≤ 3`; the bound enters only through
`PrimeRemainderPrincipalRawSlope.corrected_slope_step`, as the factor of the error of the divided
difference of `W`.

* `corrected_slope_step_cap`: that step with `|x| ≤ C`: the error is `(3 + 2C)/U` instead of `9/U`.
* `derivative_against_raw_slope_cap`: the derivative comparison with `|z − c| ≤ C`: the error is
  `(6 + 2C)/2^l` instead of `12/2^l`. The other hypotheses are unchanged.

Not proved here: the two value comparisons `chart0`, `chart1` and the four payment inequalities
are hypotheses, as in the original.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalSlope

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open CorrectedCharacterScheduledTail (body_at subst_tableData)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr radiusNumerator radiusPoint
  radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical canonical_pair canonical_unique evaluate ofGaussian_canonical
  positive_product qadd qmul represents_congr)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical qsub_represents)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (difference_chain)
open GaussianRootAlgebra (equal_of_values re_sub im_sub)
open PrimeRemainderPrincipalPrefixStep (logHead principal_prefix_step)
open PrimeRemainderPrincipalRawSlope (corrected_slope_step log_head_bound)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrimeRemainderRealWeightStep (weightFloor)
open PrimeRemainderRetainedRealChart (forward_chart_guard)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightUniformDerivative (innerNumerator scheduled_adjacent_derivative_error)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorCommonHead (unitTable subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedEulerOrdinateRecoding (weighted_phase_scaled)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (qnegative)
open GaussianRationalReciprocal (bounded_negative bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderPrincipalPoleAlgebra (pole_product_step)
open PrimeWindowTowerPrincipalSlope (forwardVertex forward_increment_at raw_head_scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `PrimeRemainderPrincipalRawSlope.corrected_slope_step` for a displacement of any size:
with `|x| ≤ C` the divided difference of the corrected product is within `(3 + 2C)/U` of
`W − x·L`. -/
theorem corrected_slope_step_cap (D x W W' L M U C : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hU : Γ ⊢[PRAAx] le one U)
    (hW' : Γ ⊢[PRAAx] canonical W') (hx : Γ ⊢[PRAAx] bounded x C one)
    (hL : Γ ⊢[PRAAx] bounded L M one) (hpay : Γ ⊢[PRAAx] le (M*U) D)
    (hm : Γ ⊢[PRAAx] distanceBounded (adjacentQuotient W W' D) (qnegative L) two U) :
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (qmul x W) (qmul (qadd x (radiusPoint one D)) W') D)
      (qsub W (qmul x L)) (num 3+C*two) U := by
  let h := radiusPoint one D
  let nL := qnegative L
  let a := radiusPoint D one
  have hDU := positive_product _ _ hD hU
  have shift := distance_mul_left (Γ := Γ) hD hU (radius_bounded one D hD) hm
  have step : Γ ⊢[PRAAx] distanceBounded (qsub W' W) (qmul h nL) two (D*U) :=
    distance_congr (qmul_roundtrip h a (qsub W' W) (inverse_radius D one hD (le_refl _))
      (qsub_canonical _ _)) (.eqRefl _) (one_mul _) (.eqRefl _) shift
  have UDU : Γ ⊢[PRAAx] le U (D*U) :=
    le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U hD)
  have small : Γ ⊢[PRAAx] bounded (qmul h nL) one U := by
    have bound := bounded_product_one_left hD (bounded_negative L M one (le_refl _) hL)
      (radius_bounded one D hD)
    exact bounded_radius_mono _ _ _ _ _ hD hU
      (le_congr (congrMul (Common.mul_one_right M).eqSymm (.eqRefl _)) (one_mul D).eqSymm hpay)
      (GaussianRationalReciprocal.bound_congr (GaussianRationalPowerAlgebra.qmul_commutative nL h)
        (.eqRefl _) (.eqRefl _) bound)
  have drop : Γ ⊢[PRAAx] distanceBounded W' W (num 3) U := by
    have b := (distance_zero_iff _ _ _ hU).iffMpr small
    have cmp := distance_triangle_same _ _ _ _ _ _ hU (distance_radius_mono_den hU UDU step) b
    exact GaussianRationalReciprocal.bound_congr
      (GaussianRationalReconstruction.qsub_zero_right (qsub W' W) (qsub_canonical _ _))
      (by ipra_ring) (.eqRefl _) cmp
  have main := distance_mul_left_one hU hx hm
  have all := sum_distance _ _ _ _ _ _ _ hU drop main
  exact distance_congr (pole_product_step D x W W' hD hW').eqSymm
    (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _)
      ((GaussianRationalPowerAlgebra.qmul_commutative x nL).eqTrans
        ((negative_product L x).eqSymm.eqTrans
          (negative_congr (GaussianRationalPowerAlgebra.qmul_commutative L x)))))
    (.eqRefl _) (.eqRefl _) all

/-- **The derivative of the principal source against the pole-corrected slope of the raw
prefix, for a displacement of any size.** At a vertex `z` with `1 ≤ a/b ≤ 3`, `|z - c| ≤ C`, from
the two value comparisons at `z` and at the forward vertex, the Horner derivative `G'(z)` is within
`(6 + 2C) / 2^l` of `W - (z-c)·M`. -/
theorem derivative_against_raw_slope_cap (q J k K p b H a j D B X s l C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le (num 7) p) (hXB : Γ ⊢[PRAAx] le X (unit B))
    (hBD : Γ ⊢[PRAAx] le B D) (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K)
    (xCap : Γ ⊢[PRAAx] bounded
      (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero)) C one)
    (chart0 : Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (centeredVertex J b H a j))
      (qmul (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero))
        (rawHead X q K p a b j (b*H) b)) (num 4) (unit s))
    (chart1 : Γ ⊢[PRAAx] distanceBounded (evaluate (source q J k) (forwardVertex J b H a j D))
      (qmul (qsub (forwardVertex J b H a j D) (centeredVertex J one zero one zero))
        (rawHead X q K p (a*D+b) (b*D) (j*D) ((b*D)*H) (b*D))) (num 4) (unit s))
    (payValue : Γ ⊢[PRAAx] le ((D*(num 4+num 4))*unit l) (two*unit s))
    (payDelta : Γ ⊢[PRAAx] le
      ((num 34*(D*D)*X+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit l) (two*(D*unit p)))
    (logPay : Γ ⊢[PRAAx] le ((two*B*(one+B))*unit l) D)
    (meshPay : Γ ⊢[PRAAx] le (meshError q J*unit l) D) :
    let z := centeredVertex J b H a j
    let c := centeredVertex J one zero one zero
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate (source q J k) z)
      (qsub (rawHead X q K p a b j (b*H) b) (qmul (qsub z c) (logHead X q K p a b j (b*H) b)))
      (num 6+two*C) (unit l) := by
  intro z c
  let T := b*D
  let z' := forwardVertex J b H a j D
  let U := unit l
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ hb hD
  have hU : Γ ⊢[PRAAx] le one U := unit_positive l
  have hs : Γ ⊢[PRAAx] le one (unit s) := unit_positive s
  have step := forward_increment_at (Γ := Γ) J b H a j D hb hD
  have headEq : Γ ⊢[PRAAx] rawHead X q K p (a*D+b) T (j*D) (T*H) T ≐
      rawHead X q K p (a*D+b) T j (b*H) b :=
    ((by
      ipra_congr (rawHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
        (var 8) : PTm 9)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
          (show Γ ⊢[PRAAx] (b*D)*H ≐ (b*H)*D by ipra_ring),.eqRefl _]
        using [PrincipalTaylorCommonRowError.subst_rawHead] :
      Γ ⊢[PRAAx] rawHead X q K p (a*D+b) T (j*D) (T*H) T ≐
        rawHead X q K p (a*D+b) T (j*D) ((b*H)*D) (b*D))).eqTrans
      (raw_head_scaled X q K p (a*D+b) T j (b*H) b D hb hD).eqSymm
  have valueErr := distance_radius_mono _ _ _ _ two U hs hU payValue
    (distance_mul_left_one hs (radius_bounded D one (le_refl _))
      (difference_distance _ _ _ _ (num 4) (num 4) (unit s) hs
        (distance_congr (.eqRefl _) (qmul_congr ((difference_chain z' z c).eqSymm.eqTrans
          ((qadd_congr step (.eqRefl _)).eqTrans (qadd_commutative _ (qsub z c)))) headEq)
          (.eqRefl _) (.eqRefl _) chart1) chart0))
  have raw := corrected_slope_step_cap D (qsub z c) (rawHead X q K p a b j (b*H) b)
    (rawHead X q K p (a*D+b) T j (b*H) b) (logHead X q K p a b j (b*H) b)
    (two*B*(one+B)) U C hD hU (sum_canonical _ _ _) xCap
    (log_head_bound X q K p a b j (b*H) b B hq hP hb ha hb hXB) logPay
    (distance_radius_mono _ _ _ _ two U (positive_product _ _ hD (unit_positive p)) hU payDelta
      (principal_prefix_step q K p a b j (b*H) b D B X hq hP hb ha hb hD hXB hBD hK))
  have half : Γ ⊢[PRAAx] le b (two*a) :=
    le_trans ha (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have halfT : Γ ⊢[PRAAx] le T (two*(a*D+b)) :=
    le_trans (mul_le_mul_right D ha) (le_trans (le_add_right (a*D) b)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (a*D+b) Common.one_le_two)))
  have chart := scheduled_adjacent_derivative_error q J k z z' D hq hD
    (centered_vertex_three_eighths_gap J b H a j hb half
      (le_trans h3 (mul_le_mul_right b (le_succ_self (num 3))))
      (le_congr (.eqRefl _) (by ipra_ring) hj) hH)
    (centered_vertex_three_eighths_gap J T H (a*D+b) (j*D) hT halfT
      (forward_chart_guard a b D h3 hD)
      (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] two*(b*H)*D ≐ two*(H*(b*D)) by ipra_ring)
        (mul_le_mul_right D hj)) hH)
    (canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb))
    (canonical_pair _ _ (normalize_well_formed _ _ hT) (normalize_well_formed _ _ hT)) step
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU
      (distance_symmetric _ _ _ _ hU
        (distance_radius_mono _ _ _ _ one U hD hU (le_congr (.eqRefl _) (one_mul D).eqSymm meshPay) chart))
      (distance_triangle_same _ _ _ _ _ _ hU valueErr raw))

#print axioms derivative_against_raw_slope_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalSlope
