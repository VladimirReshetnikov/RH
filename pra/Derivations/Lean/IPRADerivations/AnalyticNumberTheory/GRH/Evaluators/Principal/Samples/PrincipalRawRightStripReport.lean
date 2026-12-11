import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveAcceptance
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The original active principal sample pays its exact report margin
on every column whose real coordinate is at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawRightStripReport

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add code normSq scale eval_re_code eval_im_code)
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qadd represents qadd_represents represents_congr)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (comparison_of_cleared squared_tolerance_represents)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale)
open GaussianRootSchedule (binaryLength)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRawRightStripMargin (corrected_lower_sharp lower_of_sharp_right_margin)
open PrincipalRightGridFormula (denominatorT denominator_positive)
open PrincipalTaylorActiveAgreement (sample scorer_vertex)
open PrincipalTaylorActiveAcceptance (principal_vertex)
open PrincipalTaylorPrescribedAcceptance (principal_accepts_of_vertices)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPrescribedAgreement (report_length_paid workingPrecision)
open PrincipalTaylorPrescribedBudget (activeShell majorant_caps prescribedStage prescribed_stage_eq)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open RightGridVertexMargin (activeVertexContext liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The physical pole multiplier at the original mesh is at least
one in norm on the entire closed right strip. -/
theorem pole_multiplier_lower (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le (two*S) i) :
    Γ ⊢[PRAAx] lower (qadd (radiusPoint (monus (anchor J) one) one) (centeredVertex J S H i j)) one one := by
  let A := anchor J
  let u := radiusPoint (monus A one) one
  let z := centeredVertex J S H i j
  let R := scale S (radiusNumerator (monus A one))
  let V := vertexNumerator J S H i j
  let W := code ⟨i,S⟩ ⟨j,S*H⟩
  let Y := code (ZT.ofNat zero) (⟨j,S*H⟩ : ZT n)
  have hR : Γ ⊢[PRAAx] represents u R S :=
    GaussianRationalSyntheticDivision.rescale_to _ _ one S S
      (radius_represents (monus A one) one (le_refl _)) (one_mul S)
  have anchorEq := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  have hsum : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (add R V) W := by
    apply equal_of_values
    · rw [re_add]
      dsimp only [V,W,R,radiusNumerator,vertexNumerator]
      rw [re_scale,eval_re_code,eval_re_code,eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ,A]
      ipra_simps
      linear_combination -𝔞(S)*anchorEq
    · rw [im_add]
      dsimp only [V,W,R,radiusNumerator,vertexNumerator]
      rw [im_scale,eval_im_code,eval_im_code,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  have rep : Γ ⊢[PRAAx] represents (qadd u z) W S :=
    represents_congr (.eqRefl _) hsum (.eqRefl _)
      (qadd_represents _ _ _ _ _ hS hR (centered_vertex_represents J S H i j hS))
  have norm : 𝔞 (normSq W) = (𝔞 i - 𝔞 S)^2 + 𝔞 (normSq Y) := by
    rw [ComplexLogarithmRemainder.normSq_eval (Γ := Γ) W,ComplexLogarithmRemainder.normSq_eval (Γ := Γ) Y]
    dsimp only [W,Y]
    rw [eval_re_code,eval_im_code,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  have cap : Γ ⊢[PRAAx] le (S*S) (normSq W) := by
    ipra_le 𝔞 i*sl hi + sl (zero_le (normSq Y)) with norm
  exact lower_from_representation _ _ _ _ _ hS (le_refl _) rep
    (le_congr (by ipra_ring) (by ipra_ring) cap)

theorem original_precision (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let D := resolutionT q L (J+num 8)
    Γ ⊢[PRAAx] le (num 7) (prescribedStage q J L) ⋏ le (num 12) D := by
  let E := precisionExponentT q L (J+num 8)
  let B := PrincipalTaylorPrescribedBudget.majorantBits q J
  have hT : Γ ⊢[PRAAx] le one (num 13+num 11*binaryLength (num 128*L)) := by ipra_le!
  have large : Γ ⊢[PRAAx] le (num 18) E :=
    le_trans (majorant_caps q J hq).andE₁ (le_congr (Common.mul_one_right B) (.eqRefl _) (mul_le_mul_left B hT))
  have below : Γ ⊢[PRAAx] le E (prescribedStage q J L) :=
    le_congr (.eqRefl _) (prescribed_stage_eq q J L).eqSymm (le_add_right E (num 4))
  have h4 : Γ ⊢[PRAAx] le (num 4) (succ E) := by ipra_le! with [large]
  have big : Γ ⊢[PRAAx] le (num 12) (resolutionT q L (J+num 8)) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 12) (num 16)) (le_congr (pw_numeral 2 4) (.eqRefl _) (unit_monotone h4))
  exact .andI (by ipra_le! with [large, below]) big

private theorem threshold_paid (v D : PTm n) (hD : Γ ⊢[PRAAx] le (num 12) D)
    (h : Γ ⊢[PRAAx] lower v two (num 16)) : Γ ⊢[PRAAx] lower v (num 23) (num 16*D) := by
  let B := num 16*D
  have hB : Γ ⊢[PRAAx] le one B := by
    dsimp only [B]
    ipra_le! with [hD]
  have cross : Γ ⊢[PRAAx] le (num 23*num 16) (two*B) := by
    dsimp only [B]
    ipra_le! with [hD]
  exact RationalArgmin.transitive
    (comparison_of_cleared _ _ _ _ _ _ (by ipra_pos with [hB]) (by ipra_pos)
      (squared_tolerance_represents (num 23) B hB) (squared_tolerance_represents two (num 16) (by ipra_pos))
      (le_congr (by ipra_ring) (by ipra_ring) (AnalyticNumberTheory.PhiLower.le_mul_mono cross cross))) h

/-- At any exact right-strip query the literal active observation has
its uniform lower bound with the full report stage and precision. -/
theorem active_sample_lower (q J L a b tpos tneg den z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den)
    (hshift : Γ ⊢[PRAAx] lower (qadd (radiusPoint (monus (anchor J) one) one) z) one one) :
    Γ ⊢[PRAAx] lower (sample q J L a b tpos tneg den z) (num 11) (num 64) := by
  let k := prescribedStage q J L
  let s := workingPrecision q J k
  let t := activeShell q J s k
  let N := shortCutoff q t
  let B := binaryLength q+two*t
  let p := inputPrecision s N
  let K := samplingClock q J k B p b
  ipra_rcases original_precision q J L hq as ⟨hk, _⟩
  have h5 : Γ ⊢[PRAAx] le (num 5) (two*t) := by
    ipra_le! with [hk] using [t, activeShell, PrincipalTaylorPrescribedBudget.suffixPrecision, s, workingPrecision, k]
  have length : Γ ⊢[PRAAx] le (num 17) N :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 17) (num 32))
      (le_trans (le_congr (pw_numeral 2 5) (.eqRefl _) (unit_monotone h5))
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq)))
  exact corrected_lower_sharp N q K p a b tpos tneg den (anchor J) z hq length
    (le_trans (le_trans hk (le_add_right k _)) (le_add_right _ _)) hb ha hd hshift

/-- The pole-corrected raw sample has an absolute one-eighth lower
bound at every original scorer column with real part at least two. -/
theorem scorer_uniform_lower_sharp (q J L i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (two*S) i) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) (num 11) (num 64) := by
  intro H D S hi z
  have hS := denominator_positive q L H D hq (by ipra_le! with [hL])
    (by ipra_le! with [(original_precision q J L hq).andE₂])
  exact active_sample_lower q J L i S j (S*H) S z hq hS hi hS (pole_multiplier_lower J S H i j hS hi)

theorem scorer_uniform_lower (q J L i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (two*S) i) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) two (num 16) := fun hi =>
  lower_of_sharp_right_margin _ (scorer_uniform_lower_sharp q J L i j hq hL hi)

/-- Every original scorer sample in the closed right strip satisfies
the exact raw margin required by the principal acceptance receiver. -/
theorem scorer_margin (q J L i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (two*S) i) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) (num 23) (num 16*D) := fun hi =>
  threshold_paid _ _ (original_precision q J L hq).andE₂ (scorer_uniform_lower q J L i j hq hL hi)

theorem report_margin (q N y i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (two*S) i) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) (num 23) (num 16*D) :=
  scorer_margin q (reportJT q y) (reportLT N) i j hq (report_length_paid N hN)

/-- The remaining raw observations use the original active mesh on
the part of the report with real coordinate below two. -/
def leftMargins (q J L : PTm n) (Γ : List (Fm PTm n)) : Prop :=
  let H := J+num 8
  let D := resolutionT q L H
  let Δ := activeVertexContext q L H D Γ
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S := denominatorT q' L' H' D'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let z := centeredVertex J' S H' i j
  lt i (two*S) :: Δ ⊢[PRAAx] lower (sample q' J' L' i S j (S*H') S z) (num 23) (num 16*D')

theorem principal_accepts_of_left_margins (q J L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hleft : leftMargins q J L Γ) :
    let H := J+num 8
    Γ ⊢[PRAAx] RightGridAcceptance.principalBit q J L H (resolutionT q L H) ≐ one := by
  refine principal_accepts_of_vertices q J L hq hL ?_
  intro H D Δ q' J' L' H' D' S i j qpos Lbig left right top
  let z := centeredVertex J' S H' i j
  let w := sample q' J' L' i S j (S*H') S z
  have margin : Δ ⊢[PRAAx] lower w (num 23) (num 16*D') :=
    (lt_or_le i (two*S)).orE hleft (scorer_margin q' J' L' i j qpos.wk Lbig.wk Prf.hyp0)
  exact principal_vertex w q' J' D' S H' i j (unit_positive _) margin
    (scorer_vertex q' J' L' i j qpos Lbig left right top)

/-- The exact original report bit requires a raw margin only in the
active part with real coordinate below two. -/
theorem report_accepts_of_left_margins (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hleft : leftMargins q (reportJT q y) (reportLT N) Γ) :
    Γ ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one :=
  principal_accepts_of_left_margins q (reportJT q y) (reportLT N) hq (report_length_paid N hN) hleft

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawRightStripReport
