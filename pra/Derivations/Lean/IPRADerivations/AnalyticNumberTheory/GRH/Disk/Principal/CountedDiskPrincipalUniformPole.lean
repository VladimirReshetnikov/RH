import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPoleCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance

/-! A pole neighborhood independent of the counted length and the
stored degree, with a direct integer membership test on the report mesh. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUniformPole

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical canonical_pair positive_product evaluate qadd_canonical)
open GaussianRationalMetric (bounded bounded_of_cleared distanceBounded qnormSq qsub squaredTolerance)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianReconstructionRoots (norm_from_distance)
open ComplexLogarithmRemainder (normSq_code)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (eligible_node_comparison raw_floor_from_source)
open CountedDiskPrincipalRawReport (nodeFloor)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalTranslation (evaluate_congr)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower precision_budget)
open PrincipalRightUniformDerivative (innerNumerator valueCap scheduled_distance)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap three_le_eight_anchor)
open PrincipalTaylorSplit (source)
open PrincipalRawPoleSample (lower_weaken)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open RetainedLocalEvaluatorAgreement (centeredQuery subst_centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)
open RationalNormalForm (normalize_well_formed)
open CountedDiskPrincipalSplitChart (reportSplitStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (q J : PTm n) := (num 8*q)*succ (valueCap q J)

private theorem pole_vertex (J : PTm n) : Γ ⊢[PRAAx] polePoint J ≐ centeredVertex J one zero one zero := by
  have z : Γ ⊢[PRAAx] polePoint J ≐ centeredQuery J one one zero (one*zero) one := by
    change Γ ⊢[PRAAx] centeredQuery J one one zero zero one ≐ centeredQuery J one one zero (one*zero) one
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,(by ipra_ring),.eqRefl _] using [subst_centeredQuery]
  exact z.eqTrans (query_eq_vertex J one zero one zero (le_refl one))

/-- All original stored degrees preserve a 1/(4q) principal floor in
this fixed neighborhood once the original report length reaches eight. -/
theorem stored_lower (q J L w : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8)) (cw : Γ ⊢[PRAAx] canonical w)
    (near : Γ ⊢[PRAAx] distanceBounded w (centeredVertex J one zero one zero) one (denominator q J)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) w) two (num 8*q) := by
  let z := centeredVertex J one zero one zero
  let k := succ (reportSplitStage q J L)
  let A := valueCap q J
  let B := num 8*q
  let D := denominator q J
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB (Common.one_le_succ A)
  have hz := centered_vertex_three_eighths_gap (Γ := Γ) J one zero one zero (le_refl one)
    (by ipra_le 1) (by ipra_le 3) (zero_le _) (zero_le _)
  have cz : Γ ⊢[PRAAx] canonical z := canonical_pair _ _ (normalize_well_formed _ _ (le_refl one)) (normalize_well_formed _ _ (le_refl one))
  have diff := scheduled_distance q J k w z D hq hw hz cw cz hD (distance_symmetric _ _ _ _ hD near)
  have pay : Γ ⊢[PRAAx] le (A*B) (one*D) := le_congr (.eqRefl _) (by dsimp only [D,denominator,A,B]; ipra_ring)
    (mul_le_mul_right B (le_succ_self A))
  have ref : Γ ⊢[PRAAx] lower (evaluate (source q J k) z) (two+one) B := lower_congr (evaluate_congr (.eqRefl _) (pole_vertex J)) (by ipra_ring)
    (.eqRefl _) (stored_pole_lower q J L hq hL)
  exact lower_after_error _ _ two one B (le_refl one) hB ref (distance_radius_mono _ _ _ _ one B hD hB pay diff)

/-- The literal integer squared-distance guard pays the uniform pole
collar on the original counted mesh. -/
theorem at_vertex (q J L S H i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (near : Γ ⊢[PRAAx] RetainedAxisGridDistance.withinAxis S H i j (denominator q J)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredVertex J S H i j)) two (num 8*q) :=
  stored_lower q J L _ hq hL (centered_vertex_three_eighths_gap J S H i j hS hl hr hj hH)
    (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS))
    (RetainedAxisGridDistance.distance_to_axis J S H i j _ hS
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hq) (Common.one_le_succ _)) near)

private theorem center_radius (J : PTm n) :
    Γ ⊢[PRAAx] bounded (centeredVertex J one zero one zero) (monus (anchor J) one) one := by
  apply bounded_of_cleared _ _ _ _ _ (le_refl one) (le_refl one)
    (centered_vertex_represents J one zero one zero (le_refl one))
  have e := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  ipra_le 0 using
    simp only [vertexNumerator, normSq_code]
    simp only [ZT.toZ]
    ipra_simps
    rw [e]
    ring

private theorem chart_radius_near_pole (q J z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (near : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (denominator q J)) :
    Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 8) := by
  let c := centeredVertex J one zero one zero
  let E := denominator q J
  let G := monus (anchor J) one
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hE' : Γ ⊢[PRAAx] le (num 8) E := by
    unfold E denominator
    have m := mul_le_mul_left (num 8) (positive_product _ _ hq (Common.one_le_succ (valueCap q J)))
    exact le_congr (Common.mul_one_right _) (by ipra_ring) m
  have near' : Γ ⊢[PRAAx] distanceBounded z c one (num 8) :=
    distance_radius_mono _ _ _ _ _ _ (le_trans h8 hE') h8 (mul_le_mul_left one hE') near
  have bounds := norm_from_distance z c one (num 8) G one h8 (le_refl one) near' (center_radius J)
  have eG := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  have eR := natEq (eq_add_of_le (three_le_eight_anchor (Γ := Γ) J))
  have pay : Γ ⊢[PRAAx] le ((one*one+G*num 8)*num 8) (innerNumerator J*(num 8*one)) := by
    ipra_le 32 using
      dsimp only [G,innerNumerator]
      try ipra_simps
      linear_combination 64*eG-8*eR
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h8 (le_refl one)) h8 pay bounds

/-- A signed report node remains to be tested only beyond this fixed pole radius. -/
def outsidePole (q J z : PTm n) : Fm PTm n :=
  let v := qnormSq (qsub z (centeredVertex J one zero one zero))
  let w := squaredTolerance one (denominator q J)
  lt (RationalArgmin.left w v) (RationalArgmin.left v w)

/-- The original raw observation floor follows inside the uniform pole
collar at each eligible signed node. -/
theorem node_floor_or_outside (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let z := chartPoint (vertexCenter J S H j) u
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] nodeFloor q J L S H j u ⋎ outsidePole q J z) := by
  intro M B z meshNear
  let p := centeredVertex J one zero one zero
  let E := denominator q J
  let v := qnormSq (qsub z p)
  let w := squaredTolerance one E
  let W := unit (meshExponent q J L+two)
  let P := evaluate (source q J (succ (reportSplitStage q J L))) z
  let Δ := le (RationalArgmin.left v w) (RationalArgmin.left w v) :: Γ
  refine (lt_or_le (RationalArgmin.left w v) (RationalArgmin.left v w)).orE (.orI₂ Prf.hyp0) ?_
  have near : Δ ⊢[PRAAx] distanceBounded z p one E := Prf.hyp0
  have cz : Δ ⊢[PRAAx] canonical z := qadd_canonical _ _
  have floor := stored_lower q J L z hq.wk hL.wk (chart_radius_near_pole q J z hq.wk near) cz near
  have hG : Δ ⊢[PRAAx] le one (num 8*q) := positive_product _ _ (Common.one_le_succ (num 7)) hq.wk
  have room : Δ ⊢[PRAAx] le (num 16*q) W :=
    le_trans (precision_budget q J L hq.wk) (unit_monotone (by ipra_le 1))
  have fit : Δ ⊢[PRAAx] le (num 3*(num 8*q)) (two*W) :=
    le_trans (le_of_eq_add (d := num 8*q) (by ipra_ring)) (mul_le_mul_left two room)
  have paid := lower_weaken P (num 3) W two (num 8*q) (unit_positive _) hG fit floor
  exact .orI₁ (raw_floor_from_source q J L _ _ paid
    (eligible_node_comparison q J L S H i j u hq.wk hL.wk hS.wk hH.wk hl.wk hr.wk hj.wk hu.wk meshNear.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUniformPole
