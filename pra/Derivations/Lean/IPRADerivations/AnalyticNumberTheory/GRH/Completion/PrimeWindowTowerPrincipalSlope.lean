import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalSlopeAlignment

/-!
# The derivative of the pole-corrected principal source at complex vertices

`source q J k` is the scheduled Taylor table of `G(s) = (s-1)·L(s, χ₀)`. The vertex is
`z = centeredVertex J b H a j`, the centered coordinate of `s = a/b + i·(j/b - H)` with
`1 ≤ a/b ≤ 3`; the forward vertex `forwardVertex J b H a j D` is the coordinate of `s + 1/D`, on
the mesh `1/(b·D)`; the pole is `c = centeredVertex J one zero one zero`. Write
`W = rawHead X q K p a b j (b·H) b` for the literal principal prefix `Σ_{t ≤ X} χ₀(t)·t^(-s)` and
`M = logHead X q K p a b j (b·H) b` for `Σ_{t ≤ X} χ₀(t)·log t·t^(-s)`.

* `forward_increment_at`: the forward vertex minus the vertex is `1/D`.
* `raw_head_scaled`: the raw prefix does not change when the two ordinate numerators and the
  ordinate denominator are multiplied by `D`.
* `derivative_against_raw_slope_at`: if the source values at the vertex and at the forward vertex
  are within `4 / 2^s` of `(z-c)·W` and of `(z-c+1/D)·W'` (the form of
  `PrimeWindowTowerPrincipalValue.report_against_raw_product_at`; `W'` is the raw prefix at
  `s + 1/D`), then the Horner derivative `G'(z)` is within `12 / 2^l` of `W - (z-c)·M`, under four
  inequalities between the step `D`, the cutoff exponent `B` (`X ≤ 2^B`, `B ≤ D`), the phase
  clock `p` and the precisions `s`, `l`.

This is `PrimeRemainderPrincipalSlopeAlignment.report_against_raw_slope` at a complex vertex, with
the numerical conditions of its schedule stated as hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalSlope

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The vertex of the point `s + 1/D` on the mesh `1/(b·D)`. -/
def forwardVertex (J b H a j D : PTm n) : PTm n := centeredVertex J (b*D) H (a*D+b) (j*D)

private theorem same_mesh_increment (J T H i j g : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] qsub (centeredVertex J T H (i+g) j) (centeredVertex J T H i j) ≐
      radiusPoint g T := by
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

/-- **The forward vertex is `1/D` to the right of the vertex.** -/
theorem forward_increment_at (J b H a j D : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qsub (forwardVertex J b H a j D) (centeredVertex J b H a j) ≐ radiusPoint one D := by
  have hT := positive_product (Γ := Γ) b D hb hD
  have scaled : Γ ⊢[PRAAx] centeredVertex J b H a j ≐ centeredVertex J (b*D) H (a*D) (j*D) :=
    centered_vertex_scale J b H a j D hb hD
  have radius : Γ ⊢[PRAAx] radiusPoint b (b*D) ≐ radiusPoint one D :=
    (radius_congr (one_mul b).eqSymm (mul_comm b D)).eqTrans (radius_rescale one D b hD hb)
  exact (qsub_congr (.eqRefl _) scaled).eqTrans
    ((same_mesh_increment J (b*D) H (a*D) (j*D) b hT).eqTrans radius)

/-- **Rescaling the ordinate of the raw prefix.** -/
theorem raw_head_scaled (X q K p a b u v den D : PTm n)
    (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rawHead X q K p a b u v den ≐ rawHead X q K p a b (u*D) (v*D) (den*D) := by
  unfold rawHead
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ X _ _ (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X)::Γ.map Fm.shift
  have first := body_at (Γ := Δ) (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) (sh u)
    (sh v) (sh den) i
  have last := body_at (Γ := Δ) (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b)
    (sh u*sh D) (sh v*sh D) (sh den*sh D) i
  have scaled := weighted_phase_scaled (Γ := Δ) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
    (sh D) (succ i) (Order.shift_one_le hden).wk (Order.shift_one_le hD).wk
  simpa only [sh,Δ,i,Syn.shift,subst_tableData,subst_unitTable,PTm.subst_mul]
    using first.eqTrans ((qmul_congr (.eqRefl _) scaled).eqTrans last.eqSymm)

/-- **The derivative of the principal source against the pole-corrected slope of the raw
prefix.** At a vertex `z` with `1 ≤ a/b ≤ 3`, `|z - c| ≤ 3`, from the two value comparisons at
`z` and at the forward vertex, the Horner derivative `G'(z)` is within `12 / 2^l` of
`W - (z-c)·M`. -/
theorem derivative_against_raw_slope_at (q J k K p b H a j D B X s l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] le (num 7) p) (hXB : Γ ⊢[PRAAx] le X (unit B))
    (hBD : Γ ⊢[PRAAx] le B D) (hK : Γ ⊢[PRAAx] le (weightFloor p b D) K)
    (xCap : Γ ⊢[PRAAx] bounded
      (qsub (centeredVertex J b H a j) (centeredVertex J one zero one zero)) (num 3) one)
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
      (num 12) (unit l) := by
  intro z c
  let C := source q J k
  let T := b*D
  let z' := forwardVertex J b H a j D
  let x := qsub z c
  let h := radiusPoint one D
  let U := unit l
  let W := rawHead X q K p a b j (b*H) b
  let W' := rawHead X q K p (a*D+b) T j (b*H) b
  let M := logHead X q K p a b j (b*H) b
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ hb hD
  have hU : Γ ⊢[PRAAx] le one U := unit_positive l
  have hs : Γ ⊢[PRAAx] le one (unit s) := unit_positive s
  have step := forward_increment_at (Γ := Γ) J b H a j D hb hD
  have shift : Γ ⊢[PRAAx] qsub z' c ≐ qadd x h :=
    (difference_chain z' z c).eqSymm.eqTrans
      ((qadd_congr step (.eqRefl x)).eqTrans (qadd_commutative h x))
  have headEq : Γ ⊢[PRAAx] rawHead X q K p (a*D+b) T (j*D) (T*H) T ≐ W' := by
    have e : Γ ⊢[PRAAx] rawHead X q K p (a*D+b) T (j*D) (T*H) T ≐
        rawHead X q K p (a*D+b) T (j*D) ((b*H)*D) (b*D) := by
      ipra_congr (rawHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
        (var 8) : PTm 9)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
          (show Γ ⊢[PRAAx] (b*D)*H ≐ (b*H)*D by ipra_ring),.eqRefl _]
        using [PrincipalTaylorCommonRowError.subst_rawHead]
    exact e.eqTrans (raw_head_scaled X q K p (a*D+b) T j (b*H) b D hb hD).eqSymm
  have chart1' : Γ ⊢[PRAAx] distanceBounded (evaluate C z') (qmul (qadd x h) W') (num 4) (unit s) :=
    distance_congr (.eqRefl _) (qmul_congr shift headEq) (.eqRefl _) (.eqRefl _) chart1
  have divided := distance_mul_left_one hs (radius_bounded D one (le_refl _))
    (difference_distance _ _ _ _ (num 4) (num 4) (unit s) hs chart1' chart0)
  have valueErr := distance_radius_mono _ _ _ _ two U hs hU payValue divided
  have bare := principal_prefix_step q K p a b j (b*H) b D B X hq hP hb ha hb hD hXB hBD hK
  have bareErr := distance_radius_mono _ _ _ _ two U
    (positive_product _ _ hD (unit_positive p)) hU payDelta bare
  have logBound := log_head_bound X q K p a b j (b*H) b B hq hP hb ha hb hXB
  have wCan : Γ ⊢[PRAAx] canonical W' := sum_canonical _ _ _
  have raw := corrected_slope_step D x W W' M (two*B*(one+B)) U hD hU wCan xCap logBound logPay
    bareErr
  have half : Γ ⊢[PRAAx] le b (two*a) :=
    le_trans ha (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have a4 : Γ ⊢[PRAAx] le a (num 4*b) := le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have zIn : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J b H a j hb half a4
      (le_congr (.eqRefl _) (by ipra_ring) hj) hH
  have halfT : Γ ⊢[PRAAx] le T (two*(a*D+b)) :=
    le_trans (mul_le_mul_right D ha)
      (le_trans (le_add_right (a*D) b)
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (a*D+b) Common.one_le_two)))
  have zIn' : Γ ⊢[PRAAx] bounded z' (innerNumerator J) (num 8) :=
    centered_vertex_three_eighths_gap J T H (a*D+b) (j*D) hT halfT
      (forward_chart_guard a b D h3 hD)
      (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] two*(b*H)*D ≐ two*(H*(b*D)) by ipra_ring)
        (mul_le_mul_right D hj)) hH
  have zCan : Γ ⊢[PRAAx] canonical z :=
    canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb)
  have zCan' : Γ ⊢[PRAAx] canonical z' :=
    canonical_pair _ _ (normalize_well_formed _ _ hT) (normalize_well_formed _ _ hT)
  have chart := scheduled_adjacent_derivative_error q J k z z' D hq hD zIn zIn' zCan zCan' step
  have first := distance_symmetric _ _ _ _ hU (distance_radius_mono _ _ _ _ one U hD hU
    (le_congr (.eqRefl _) (one_mul D).eqSymm meshPay) chart)
  have total := distance_triangle_same _ _ _ _ _ _ hU first
    (distance_triangle_same _ _ _ _ _ _ hU valueErr raw)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalSlope
