import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedRealChart

/-!
# The retained Taylor chart at complex points right of one

`PrimeRemainderRetainedRealChart` reads the original retained Taylor polynomial at the real chart
vertex `a/b` (`vertex J a b = centeredVertex J b 0 a 0`). This module reads it at the complex
vertex

  `s = a/b + i·(j − b·H)/b`,   `b < a ≤ 3b` (or `≤ 4b` for values),   `j ≤ 2·b·H`,   `H ≤ J + 8`,

that is, at any rational point of the rectangle `1 < Re s ≤ 3`, `|Im s| ≤ H`, inside the chart of
level `J`. The Dirichlet side of the same point is the original fractional name
`RawCharacterFractionalLogName.data q o a b j (b·H) b k` (positive ordinate part `j/b`, negative
part `H`, denominator `b`), which already accepts arbitrary ordinates.

Proved, for arbitrary terms:

* `value_against_name`: at every later stage `k ≥ clock s` the scheduled Taylor value at the
  complex vertex is within `3/2^s` of the Dirichlet value name at precision `s`;
* `forward_increment`: the complex vertex moved to `(a·D+b)/(b·D) + i·(j·D − b·D·H)/(b·D)` is
  exactly the real step `1/D` to the right;
* `forward_difference_against_derivative`: the divided difference with step `1/D` of the scheduled
  Taylor polynomial is within `stepCost q J / D` of its Horner derivative at the complex vertex.

The ordinate enters only through the vertex; the chart and the name bounds are uniform in it.
Nothing is assumed beyond the hypotheses in each signature.
-/

set_option autoImplicit false
set_option maxHeartbeats 675000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapChart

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
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterFractionalLogName (nameF data subst_data)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorEvaluationName (clock later_observation sample_at scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorRightDividedDifference (scheduled_derivative_error_at_step)
open RetainedWideVertexAgreement (query_eq_vertex)
open RightGridVertexTranslation (centered_vertex_inner_disk centered_vertex_represents vertexNumerator)
open PrimeRemainderRetainedRealChart (forward_right_guard forward_chart_guard stepCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart vertex of `a/b + i·(j − b·H)/b`. -/
def vertex (J a b H j : PTm n) : PTm n := centeredVertex J b H a j

ipra_subst vertex [subst_centeredVertex]

/-- The Horner derivative of the scheduled Taylor polynomial at the complex vertex. -/
def derivative (q o J k a b H j : PTm n) : PTm n :=
  GaussianRationalHornerDerivative.evaluate (tableAt q o J k (coefficientPrecisionFor q J k)) (vertex J a b H j)

/-- The ordinate condition `j ≤ 2·b·H` survives the refinement `b ↦ b·D`. -/
theorem ordinate_scaled (b H j D : PTm n) (hj : Γ ⊢[PRAAx] le j (two*(b*H))) :
    Γ ⊢[PRAAx] le (j*D) (two*((b*D)*H)) :=
  le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right D hj)

theorem chart_admitted (q o J a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q o J (vertex J a b H j) := by
  have left : Γ ⊢[PRAAx] le b (num 32*a) := le_trans ha
    (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a (Common.one_le_succ (num 31))))
  have ord := le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm b H)) hj
  have disk := centered_vertex_inner_disk J b H a j hb left h4 ord hH
  have read := query_eq_vertex J b H a j hb
  exact .andI (Common.pos_of_one_le hq) (.andI ho (.andI
    (GaussianRationalHorner.canonical_congr read.eqSymm (qsub_canonical _ _)) (equivalent_inner_radius J _ disk)))

/-- Each retained Taylor value at a later stage agrees with the original fractional value name at
the same complex point. -/
theorem value_against_name (s k q o J a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (clock s) k) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k (vertex J a b H j))
      (ap2 nameF s (data q o a b j (b*H) b zero)) (num 3) (unit s) := by
  let z := vertex J a b H j
  have named := cross_diagonal_at s (RetainedFractionalVertexAgreement.cross_agreement q o J a b H j
    hq ho hb ha h4 hj hH)
  have stage := later_observation s k q o J z (chart_admitted q o J a b H j hq ho hb (le_of_lt ha) h4 hj hH) hk
  have both := distance_triangle_same _ _ _ _ _ _ (unit_positive s) stage
    (distance_congr (sample_at s q o J z) (.eqRefl _) (.eqRefl _) (.eqRefl _) named)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) both

private theorem same_mesh_increment (J T H i g j : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] qsub (centeredVertex J T H (i+g) j) (centeredVertex J T H i j) ≐ radiusPoint g T := by
  let z := centeredVertex J T H i j
  let w := centeredVertex J T H (i+g) j
  have rep := qsub_represents _ _ _ _ T hT
    (centered_vertex_represents J T H (i+g) j hT) (centered_vertex_represents J T H i j hT)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (vertexNumerator J T H (i+g) j) (vertexNumerator J T H i j))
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

/-- The refined complex vertex is exactly the real distance `1/D` to the right. -/
theorem forward_increment (J a b H j D : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qsub (vertex J (a*D+b) (b*D) H (j*D)) (vertex J a b H j) ≐ radiusPoint one D := by
  have hT := positive_product (Γ := Γ) b D hb hD
  have scaled : Γ ⊢[PRAAx] vertex J a b H j ≐ centeredVertex J (b*D) H (a*D) (j*D) :=
    centered_vertex_scale J b H a j D hb hD
  have radius : Γ ⊢[PRAAx] radiusPoint b (b*D) ≐ radiusPoint one D :=
    (radius_congr (one_mul b).eqSymm (mul_comm b D)).eqTrans (radius_rescale one D b hD hb)
  exact (qsub_congr (.eqRefl _) scaled).eqTrans ((same_mesh_increment J (b*D) H (a*D) b (j*D) hT).eqTrans radius)

/-- At a complex chart point right of one, the real divided difference of the retained polynomial
gives its derivative. -/
theorem forward_difference_against_derivative (q o J k a b H j D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded
      (PrincipalRightRawDifference.adjacentQuotient (scheduled q o J k (vertex J a b H j))
        (scheduled q o J k (vertex J (a*D+b) (b*D) H (j*D))) D)
      (derivative q o J k a b H j) (stepCost q J) D := by
  let z := vertex J a b H j
  let w := vertex J (a*D+b) (b*D) H (j*D)
  have base := chart_admitted q o J a b H j hq ho hb ha
    (le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))) hj hH
  have future := chart_admitted q o J (a*D+b) (b*D) H (j*D) hq ho (positive_product _ _ hb hD)
    (le_of_lt (forward_right_guard a b D hb ha)) (forward_chart_guard a b D h3 hD)
    (ordinate_scaled b H j D hj) hH
  exact scheduled_derivative_error_at_step q o J k z w (radiusPoint one D) (radiusPoint D one) D
    (Common.pos_of_one_le hq) ho hD base.andE₂.andE₂ future.andE₂.andE₂
    (forward_increment J a b H j D hb hD) (radius_bounded one D hD) (inverse_radius one D (le_refl _) hD)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapChart
