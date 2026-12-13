import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronWindingGeometry

/-!
# Positions of the chart points `s = 0` and `s = 1` relative to the marked cut rectangle

`WeightedContourRH.rh_of_reference_contour` takes the hypotheses `av0` and `av1`: the chart
points `r0` (`s = 0`) and `chartOne r0` (`s = 1`) either fail the crossing test of the marked
cut rectangle or lie strictly inside it. Its docstring notes they should follow from
`RHContourListsCut.marked_cut_left` when `r0 = chartOrigin J = centered J 0 1 0 0`. This module
proves both, unconditionally, in the exclusion context `rootContext Γ n₀ y q`
(`100 ≤ n₀`, `1 ≤ q` in `Γ`):

* `origin_coordinates`, `one_coordinates`: the raw coordinates of `centered J 0 1 0 0` and of
  `chartOne (centered J 0 1 0 0)`, i.e. `Re s = 0`, `Re s = 1` and `Im s = 0`, read off the
  normalized codes.
* `origin_outside`: `s = 0` fails the crossing test of every rectangle with `1 ≤ L`.
* `one_inside`: `s = 1` is strictly inside every rectangle with `L < S` and `1 ≤ U`.
* `marked_left_positive`, `marked_left_lt_mesh`, `marked_height_positive`: in the exclusion
  context, `1 ≤ L'`, `L' < S'` and `1 ≤ U'` for the marks of the marked cut rectangle. The
  last uses the root of the context, which lies strictly inside the cut rectangle, so the cut
  height is positive.
* `marked_origin_outside`, `marked_one_inside`: the two positions for the marked cut rectangle.
* `chart_av0`, `chart_av1`: the hypotheses `av0`, `av1` of `rh_of_reference_contour` at
  `r0 y = centered (unitJ y) 0 1 0 0` (definitionally `chartOrigin (unitJ y)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartPositions

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianRationalHorner (represents ofGaussian_represents qadd_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianDominantPairAlgebra (represents_cross)
open ComplexLogarithmRemainder (code oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_re equal_im re_scale im_scale re_add im_add)
open GaussianRationalReciprocal (qone)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff crossing_bit_cases)
open QuarticTaylorCoefficientProgram (anchor)
open WeightedContourTables (chartOne)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHRootGuardExclusion (rootContext)
open RHContourExclusion (anchorJ meshS theRoot of_outer rect_in_context)
open RHContourCut (cutS cutL cutU cut_rectangle)
open RHContourListsMarks (fine fine_positive)
open RHContourListsCut (markedS markedL markedU marked_cut_left marked_cut_height)
open RHEndpointUnit (cutoff unitContext)
open RHEndpoint (cutoff_ge)
open RHContour (AtCutoffs unitJ)
open RHContourListsMarked (unitMarkS unitMarkL unitMarkU)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart point of `s = 0` (definitionally `WeightedContourRH.chartOrigin J`). -/
abbrev origin (J : PTm n) : PTm n := centered J zero one zero zero

private theorem lt_add_right' {a b : PTm n} (d : PTm n) (h : Γ ⊢[PRAAx] lt a b) :
    Γ ⊢[PRAAx] lt (a+d) (b+d) :=
  le_congr (succ_add a d) (.eqRefl _) (add_le_add_right d h)

/-! ### Raw coordinates of the two chart points -/

/-- `Re s = 0` and `Im s = 0` at `origin J`. -/
theorem origin_coordinates (J : PTm n) :
    Γ ⊢[PRAAx] (realPositive J (origin J) ≐ realNegative (origin J)) ⋏
      (imagPositive (origin J) ≐ imagNegative (origin J)) := by
  let r := origin J
  let A := code (⟨zero,one*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)
  have eq := represents_cross (Γ := Γ) r (rawGaussian r) A (rawDen r) one (raw_represents r)
    (ofGaussian_represents A one (le_refl one))
  have real : Γ ⊢[PRAAx] realPositive J r ≐ realNegative r := by
    have er := equal_re eq
    dsimp only [A] at er
    simp only [re_scale,eval_re_code] at er
    apply deriveNat
    dsimp only [realPositive,realNegative]
    simp only [ZT.toZ] at er
    ipra_simps
    linear_combination er
  have imag : Γ ⊢[PRAAx] imagPositive r ≐ imagNegative r := by
    have ei := equal_im eq
    dsimp only [A] at ei
    simp only [im_scale,eval_im_code] at ei
    simp only [ZT.toZ] at ei
    apply deriveNat
    dsimp only [imagPositive,imagNegative]
    ipra_simps
    linear_combination ei
  exact .andI real imag

/-- `Re s = 1` and `Im s = 0` at `chartOne (origin J)`. -/
theorem one_coordinates (J : PTm n) :
    Γ ⊢[PRAAx] (realPositive J (chartOne (origin J)) ≐
        rawDen (chartOne (origin J))+realNegative (chartOne (origin J))) ⋏
      (imagPositive (chartOne (origin J)) ≐ imagNegative (chartOne (origin J))) := by
  let r := chartOne (origin J)
  let A := code (⟨zero,one*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)
  have h0 : Γ ⊢[PRAAx] represents (origin J) A one := ofGaussian_represents A one (le_refl one)
  have h1 : Γ ⊢[PRAAx] represents (qone : PTm n) oneCode one :=
    ofGaussian_represents oneCode one (le_refl one)
  have hs : Γ ⊢[PRAAx] represents r (ComplexLogarithmRemainder.add A oneCode) one :=
    qadd_represents _ _ _ _ _ (le_refl one) h0 h1
  have eq := represents_cross (Γ := Γ) r (rawGaussian r) _ (rawDen r) one (raw_represents r) hs
  have real : Γ ⊢[PRAAx] realPositive J r ≐ rawDen r+realNegative r := by
    have er := equal_re eq
    dsimp only [A, oneCode] at er
    simp only [re_scale,re_add,eval_re_code] at er
    apply deriveNat
    dsimp only [realPositive,realNegative]
    simp only [ZT.toZ, ZT.ofNat] at er
    ipra_simps
    linear_combination er
  have imag : Γ ⊢[PRAAx] imagPositive r ≐ imagNegative r := by
    have ei := equal_im eq
    dsimp only [A, oneCode] at ei
    simp only [im_scale,im_add,eval_im_code] at ei
    simp only [ZT.toZ, ZT.ofNat] at ei
    apply deriveNat
    dsimp only [imagPositive,imagNegative]
    ipra_simps
    linear_combination ei
  exact .andI real imag

/-! ### Positions relative to an arbitrary rectangle -/

/-- `s = 0` fails the crossing test of every rectangle whose left numerator is positive. -/
theorem origin_outside (J S L U : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] crossingBit J S L U (origin J) ≐ zero := by
  let r := origin J
  have hD : Γ ⊢[PRAAx] le one (rawDen r) := raw_den_positive r
  have co := (origin_coordinates (Γ := Γ) J).andE₁
  have gap : Γ ⊢[PRAAx] lt (S*realPositive J r) (L*rawDen r+S*realNegative r) :=
    lt_congr (congrMul (.eqRefl S) co).eqSymm (.eqRefl _)
      (le_congr (by ipra_ring) (.eqRefl _)
        (add_le_add_right (S*realNegative r) (Common.one_le_mul _ _ hL hD)))
  refine .orE (crossing_bit_cases J S L U r) Prf.hyp0 ?_
  have hit := Prf.impE (crossing_bit_iff (Γ := Γ) J S L U r).andE₁.wk Prf.hyp0
  exact not_succ_le_self _ _ (le_trans gap.wk hit.andE₁)

/-- `s = 1` is strictly inside every rectangle `[L/S, 2] × [−U/S, U/S]` with `L < S`,
`1 ≤ U`. -/
theorem one_inside (J S L U : PTm n) (hLS : Γ ⊢[PRAAx] lt L S)
    (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] strictInterior J S L U (chartOne (origin J)) := by
  let r := chartOne (origin J)
  let D := rawDen r
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive r
  have co := one_coordinates (Γ := Γ) J
  have real : Γ ⊢[PRAAx] S*realPositive J r ≐ S*D+S*realNegative r :=
    (congrMul (.eqRefl S) co.andE₁).eqTrans (by ipra_ring)
  have imag : Γ ⊢[PRAAx] S*imagPositive r ≐ S*imagNegative r := congrMul (.eqRefl S) co.andE₂
  have Ls : Γ ⊢[PRAAx] lt (L*D+S*realNegative r) (S*realPositive J r) :=
    lt_congr (.eqRefl _) real.eqSymm (by ipra_le sl hLS * sl (zero_le D) + sl hD)
  have Rs : Γ ⊢[PRAAx] lt (realPositive J r) (two*D+realNegative r) :=
    lt_congr co.andE₁.eqSymm (.eqRefl _) (by ipra_le sl hD)
  have py := Common.one_le_mul _ _ hU hD
  have lo : Γ ⊢[PRAAx] lt (S*imagNegative r) (U*D+S*imagPositive r) :=
    lt_congr ((zero_add _).eqTrans imag) (.eqRefl _) (lt_add_right' (S*imagPositive r) py)
  have hi : Γ ⊢[PRAAx] lt (S*imagPositive r) (U*D+S*imagNegative r) :=
    lt_congr ((zero_add _).eqTrans imag.eqSymm) (.eqRefl _) (lt_add_right' (S*imagNegative r) py)
  exact .andI Ls (.andI Rs (.andI lo hi))

/-! ### The marks of the marked cut rectangle in the exclusion context -/

section Marks

variable (n₀ y q : PTm n) (Ru Rt : PTm (n+1))

/-- `1 ≤ L'`: the left side lies strictly right of the critical line. -/
theorem marked_left_positive (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one (markedL n₀ y q Ru Rt) := by
  have h := (marked_cut_left (Γ := Γ) n₀ y q Ru Rt hn₀ hq).andE₁
  ipra_cases (zero_or_succ (markedL n₀ y q Ru Rt)) as [h0, hs] with [h]
  · refine .botE _ (not_succ_le_self zero _ ?_)
    have e := natEq h0
    ipra_le sl h + sl (zero_le (markedS n₀ y q Ru Rt)) with 2 * e
  · exact Order.zero_lt_of_eq_succ hs

/-- `L' < S'`: the left side lies strictly left of `Re s = 1`. -/
theorem marked_left_lt_mesh (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] lt (markedL n₀ y q Ru Rt) (markedS n₀ y q Ru Rt) := by
  have h := (marked_cut_left (Γ := Γ) n₀ y q Ru Rt hn₀ hq).andE₂.andE₁
  have hT : rootContext Γ n₀ y q ⊢[PRAAx] le (num 8) (Syn.shift (OneSidedReportScaleTerms.reportLT n₀)) := by
    have h0 := of_outer (Γ := Γ) n₀ y q (Order.shift_le (report_length_paid n₀ hn₀))
    simpa only [Syn.shift, num, PTm.subst_succ, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using h0
  have hcut : rootContext Γ n₀ y q ⊢[PRAAx] le (cutL n₀ y q*fine (append Ru Rt))
      (cutS n₀ y q*fine (append Ru Rt)) := by
    apply mul_le_mul_right
    dsimp only [cutL, cutS]
    apply mul_le_mul_right
    ipra_le 8 * sl hT + 63
  dsimp only [markedS, RHContourListsMarks.markS]
  exact le_trans h hcut

/-- `1 ≤ U'`: the marked half-height is positive. The root of the context lies strictly inside
the cut rectangle, so the cut height `cutU` is positive. -/
theorem marked_height_positive (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx] le one (markedU n₀ y q Ru Rt) := by
  have c := (cut_rectangle (Γ := Γ) n₀ y q hn₀ hq).andE₂.andE₂
  have lo := c.andE₂.andE₂.andE₁
  have hi := c.andE₂.andE₂.andE₂
  have hU : rootContext Γ n₀ y q ⊢[PRAAx] le one (cutU n₀ y q) := by
    ipra_cases (zero_or_succ (cutU n₀ y q)) as [h0, hs] with [lo, hi]
    · refine .botE _ (not_succ_le_self zero _ ?_)
      have z : (cutU n₀ y q ≐ zero) :: rootContext Γ n₀ y q ⊢[PRAAx]
          cutU n₀ y q*rawDen (theRoot n₀ y q) ≐ zero :=
        (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
      have lo' := lt_congr (.eqRefl _) (congrAdd z (.eqRefl _)) lo
      have hi' := lt_congr (.eqRefl _) (congrAdd z (.eqRefl _)) hi
      ipra_le sl lo' + sl hi' + 1
    · exact Order.zero_lt_of_eq_succ hs
  have hm := (marked_cut_height n₀ y q Ru Rt (rootContext Γ n₀ y q)).andE₁
  exact le_trans (Common.one_le_mul _ _ hU (fine_positive _)) hm

/-- `s = 0` fails the crossing test of the marked cut rectangle. -/
theorem marked_origin_outside (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx]
      crossingBit (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
        (markedU n₀ y q Ru Rt) (origin (anchorJ y q)) ≐ zero :=
  origin_outside _ _ _ _ (marked_left_positive n₀ y q Ru Rt hn₀ hq)

/-- `s = 1` lies strictly inside the marked cut rectangle. -/
theorem marked_one_inside (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q) :
    rootContext Γ n₀ y q ⊢[PRAAx]
      strictInterior (anchorJ y q) (markedS n₀ y q Ru Rt) (markedL n₀ y q Ru Rt)
        (markedU n₀ y q Ru Rt) (chartOne (origin (anchorJ y q))) :=
  one_inside _ _ _ _ (marked_left_lt_mesh n₀ y q Ru Rt hn₀ hq) (marked_height_positive n₀ y q Ru Rt hn₀ hq)

end Marks

/-! ### The hypotheses `av0`, `av1` of `rh_of_reference_contour` -/

/-- The hypothesis `av0` of `WeightedContourRH.rh_of_reference_contour` at
`r0 y = chartOrigin (unitJ y)`. -/
theorem chart_av0 (Ru Rt : PTm 1 → PTm 2) :
    AtCutoffs fun y =>
      (crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (origin (unitJ y)) ≐ zero) ⋎
        strictInterior (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (origin (unitJ y)) := fun y _ =>
  .orI₁ (marked_origin_outside cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one))

/-- The hypothesis `av1` of `WeightedContourRH.rh_of_reference_contour` at
`r0 y = chartOrigin (unitJ y)`. -/
theorem chart_av1 (Ru Rt : PTm 1 → PTm 2) :
    AtCutoffs fun y =>
      (crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (chartOne (origin (unitJ y))) ≐ zero) ⋎
        strictInterior (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (chartOne (origin (unitJ y))) := fun y _ =>
  .orI₂ (marked_one_inside cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one))

#print axioms origin_coordinates
#print axioms one_coordinates
#print axioms origin_outside
#print axioms one_inside
#print axioms marked_left_positive
#print axioms marked_left_lt_mesh
#print axioms marked_height_positive
#print axioms chart_av0
#print axioms chart_av1

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartPositions
