import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFractionalVertexAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealDerivative

/-! Real forward differences on the original retained Taylor chart
at variable strict-right rational arguments. -/

set_option autoImplicit false
set_option maxHeartbeats 675000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedRealChart

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr radiusNumerator radiusPoint radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (canonical_unique positive_product ofGaussian_canonical represents_congr)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical qsub_represents)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRootAlgebra (equal_of_values re_sub im_sub)
open GeneratedExponentTables (count)
open PrincipalRightRawDifference (adjacentQuotient)
open PrimeRemainderPrincipalRealDerivative (real_query)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterFractionalLogName (nameF data subst_data)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedTaylorEvaluationName (clock later_observation sample_at scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)
open RightGridVertexTranslation (centered_vertex_inner_disk centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vertex (J a b : PTm n) : PTm n := centeredVertex J b zero a zero

ipra_subst vertex [subst_centeredVertex,PTm.subst_zero]

def derivative (q o J k a b : PTm n) : PTm n :=
  GaussianRationalHornerDerivative.evaluate (tableAt q o J k (coefficientPrecisionFor q J k)) (vertex J a b)

def stepCost (q J : PTm n) : PTm n := magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J

private theorem chart_admitted (q o J a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b)) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J (vertex J a b) := by
  have left : Γ ⊢[PRAAx] le b (num 32*a) := le_trans ha
    (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a (Common.one_le_succ (num 31))))
  have disk := centered_vertex_inner_disk J b zero a zero hb left h4 (zero_le _) (zero_le _)
  have read := real_query (Γ := Γ) J b a hb
  exact .andI (Common.pos_of_one_le hq) (.andI ho (.andI
    (GaussianRationalHorner.canonical_congr read.eqSymm (qsub_canonical _ _)) (equivalent_inner_radius J _ disk)))

/-- Each original retained Taylor value at a later stage agrees with
the original fractional value name at the same physical real point. -/
theorem value_against_name (s k q o J a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b))
    (hk : Γ ⊢[PRAAx] le (clock s) k) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k (vertex J a b))
      (ap2 nameF s (data q o a b zero zero b zero)) (num 3) (unit s) := by
  let z := vertex J a b
  have named := cross_diagonal_at s (RetainedFractionalVertexAgreement.cross_agreement q o J a b zero zero
    hq ho hb ha h4 (zero_le _) (zero_le _))
  have raw : Γ ⊢[PRAAx] data q o a b zero (b*zero) b zero ≐ data q o a b zero zero b zero := by
    ipra_congr (data (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl q,.eqRefl o,.eqRefl a,.eqRefl b,.eqRefl zero,(by ipra_ring),.eqRefl b,.eqRefl zero]
      using [subst_data]
  have stage := later_observation s k q o J z (chart_admitted q o J a b hq ho hb (le_of_lt ha) h4) hk
  have both := distance_triangle_same _ _ _ _ _ _ (unit_positive s) stage
    (distance_congr (sample_at s q o J z) (.eqRefl _) (.eqRefl _) (.eqRefl _) named)
  exact distance_congr (.eqRefl _) (congrAp2 nameF (.eqRefl _) raw) (by ipra_ring) (.eqRefl _) both

private theorem same_mesh_increment (J T i g : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] qsub (vertex J (i+g) T) (vertex J i T) ≐ radiusPoint g T := by
  let z := vertex J i T
  let w := vertex J (i+g) T
  have rep := qsub_represents _ _ _ _ T hT
    (centered_vertex_represents J T zero (i+g) zero hT) (centered_vertex_represents J T zero i zero hT)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (vertexNumerator J T zero (i+g) zero) (vertexNumerator J T zero i zero))
      (radiusNumerator g) := by
    apply equal_of_values
    · rw [re_sub]
      simp only [vertexNumerator,radiusNumerator,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      try ipra_simps
      ring
    · rw [im_sub]
      simp only [vertexNumerator,radiusNumerator,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qsub_canonical w z) (ofGaussian_canonical _ _ hT) hT
    (represents_congr (.eqRefl _) e (.eqRefl _) rep) (radius_represents g T hT)

/-- The refined chart vertex is exactly a positive physical distance 1/D
to the right of the original vertex. -/
theorem forward_increment (J a b D : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qsub (vertex J (a*D+b) (b*D)) (vertex J a b) ≐ radiusPoint one D := by
  have hT := positive_product (Γ := Γ) b D hb hD
  have scaled : Γ ⊢[PRAAx] vertex J a b ≐ vertex J (a*D) (b*D) := by
    unfold vertex
    refine (centered_vertex_scale J b zero a zero D hb hD).eqTrans ?_
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl (b*D),.eqRefl zero,.eqRefl (a*D),zero_mul D] using [subst_centeredVertex]
  have radius : Γ ⊢[PRAAx] radiusPoint b (b*D) ≐ radiusPoint one D :=
    (radius_congr (one_mul b).eqSymm (mul_comm b D)).eqTrans (radius_rescale one D b hD hb)
  exact (qsub_congr (.eqRefl _) scaled).eqTrans ((same_mesh_increment J (b*D) (a*D) b hT).eqTrans radius)

theorem forward_right_guard (a b D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] lt (b*D) (a*D+b) :=
  le_trans (le_congr (succ_eq_add_one (b*D)).eqSymm (.eqRefl _) (add_le_add_left (b*D) hb))
    (add_le_add_right b (mul_le_mul_right D ha))

theorem forward_chart_guard (a b D : PTm n)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (a*D+b) (num 4*(b*D)) := by
  have hB := le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b hD)
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (mul_le_mul_right D h3) hB)

/-- At an arbitrary strict-right real chart point, the divided
difference of the original polynomial gives its physical derivative. -/
theorem forward_difference_against_derivative (q o J k a b D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (scheduled q o J k (vertex J a b)) (scheduled q o J k (vertex J (a*D+b) (b*D))) D)
      (derivative q o J k a b) (stepCost q J) D := by
  let z := vertex J a b
  let w := vertex J (a*D+b) (b*D)
  have base := chart_admitted q o J a b hq ho hb ha (le_trans h3 (mul_le_mul_right b (le_succ_self (num 3))))
  have future := chart_admitted q o J (a*D+b) (b*D) hq ho (positive_product _ _ hb hD)
    (le_of_lt (forward_right_guard a b D hb ha)) (forward_chart_guard a b D h3 hD)
  exact scheduled_derivative_error_at_step q o J k z w (radiusPoint one D) (radiusPoint D one) D
    (Common.pos_of_one_le hq) ho hD base.andE₂.andE₂ future.andE₂.andE₂
    (forward_increment J a b D hb hD) (radius_bounded one D hD) (inverse_radius one D (le_refl _) hD)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedRealChart
