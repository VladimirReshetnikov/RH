import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCharacterMarks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReportClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyApart

/-! Every right-side vertex is a fixed distance from all roots in
each untwisted block. The separation depends only on modulus and
chart, independently of the split lengths and the vertex denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightMargin

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalSplitCenter (report_split_success)
open FarRightSums (ownRoots)
open FloorFromMarginCaps (principal_centre_cap wide_inner fit_nonprincipal_wide)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values_succ)
open GridCoverVertex (signed_position_of_difference signed_vertex_canonical)
open JoinNoGoOrder (lower_mono)
open MarginFamilyApart (gap_of_room)
open MarginFamilyCharacterMargin (cap_positive)
open MarginFamilyCharacters (charCap nonprincipal_centre_cap)
open MarginStepApart (nonprincipal_apart principal_apart)
open PrincipalRawRightStripReport (original_precision)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedPrincipalLeftBinMark (principalRoots)
open RHLargeValueMargin (margin_fit)
open TubeMarksNodes (factorsApart)
open TwistThetaClosedReport (position)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (q J : PTm n) := num 32*(num 10*charCap q J)*num 8
ipra_subst scale

theorem positive (q J : PTm n) : Γ ⊢[PRAAx] le one (scale q J) := by
  ipra_pos with [cap_positive (Γ := Γ) q J] using [scale]

theorem half (q J : PTm n) : Γ ⊢[PRAAx] le (two*(num 10*one)) (scale q J) := by
  ipra_le! with [cap_positive (Γ := Γ) q J] using [scale]

theorem gap (q J p : PTm n) (hp : Γ ⊢[PRAAx] le (num 4) p) :
    Γ ⊢[PRAAx] lt ((num 8*(num 10*charCap q J)*one*unit p+scale q J)*num 8)
      (one*(unit p*scale q J)) := by
  have h : Γ ⊢[PRAAx] le (num 16) (unit p) :=
    le_congr (pw_numeral 2 4) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  exact gap_of_room _ _ _ _ _ (by ipra_pos) (cap_positive _ _) (by ipra_pos)
    (by ipra_le! with [h])

def point (J D j : PTm n) := centeredVertex J D (J+num 8) (two*D) j

theorem geometry (J D j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] le j (two*(D*(J+num 8)))) :
    Γ ⊢[PRAAx] canonical (point J D j) ⋏ position J (point J D j) ⋏
      bounded (point J D j) (anchor J) one := by
  have pos : Γ ⊢[PRAAx] position J (point J D j) :=
    signed_position_of_difference J D (two*D) j (D*(J+num 8)) hD (by ipra_le!) (by ipra_le!)
      (by ipra_le! with [hj]) (by ipra_le!)
  exact .andI (signed_vertex_canonical _ _ _ _ _ hD) (.andI pos
    (bounded_radius_mono _ _ (num 128) _ one (by ipra_pos) (le_refl _)
      (by ipra_le! with [Common.monus_le_self (Γ := Γ) (num 8*anchor J) (num 3)])
      (wide_inner _ _ pos)))

theorem retained (q o J k D j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] le j (two*(D*(J+num 8)))) :
    Γ ⊢[PRAAx] factorsApart (ownRoots q o J k) (point J D j) one (scale q J) := by
  let z := point J D j
  ipra_rcases geometry J D j hD hj as ⟨can,pos,room⟩
  have late : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 8)) (succ k) :=
    le_congr (by unfold RetainedTaylorEvaluationName.clock; ipra_ring) (.eqRefl _) (Common.succ_le_succ hk)
  have low := RetainedTaylorRightStripMargin.stored_lower (num 8) q o J (succ k) D (J+num 8)
    (two*D) j hq ho hD (le_refl _) (by ipra_le!) hj (le_refl _) (le_refl _) late
  have read := lower_congr (values_succ q J (succ k) z o ho) (.eqRefl _) (.eqRefl _) low
  have eq := Common.pos_of_one_le hq
  exact nonprincipal_apart q o J k z (num 10) (charCap q J) one (num 8) one (scale q J)
    eq ho (split_success _ _ _ _ hq ho hk) can room (by ipra_pos) (positive _ _) (by ipra_pos)
    (half _ _) (nonprincipal_centre_cap q o J k z _ _ eq ho (by ipra_pos)
      (wide_inner _ _ pos) (fit_nonprincipal_wide _))
    (lower_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos) read (by ipra_le!))
    (gap _ _ _ (le_trans (by ipra_le!) (le_trans hk (le_succ_self _))))

theorem principal (q J L D j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] le j (two*(D*(J+num 8)))) :
    Γ ⊢[PRAAx] factorsApart (principalRoots q J L) (point J D j) one (scale q J) := by
  let z := point J D j
  let t := reportSplitStage q J L
  ipra_rcases geometry J D j hD hj as ⟨can,pos,room⟩
  have data := PrincipalRightStripSplitMargin.strip_evaluator_data q J L D (J+num 8) (two*D) j
    hq hL hD (le_refl _) (by ipra_le!) hj (le_refl _)
  have len := (original_precision q J L hq).andE₁
  have hp : Γ ⊢[PRAAx] le (num 4) (succ t) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (le_trans (by ipra_pos) len))
      (le_trans (by ipra_le!) len)
  exact principal_apart q J t z (num 10) (charCap q J) one (num 8) one (scale q J)
    (report_split_success _ _ _ hq hL) can room (by ipra_pos) (positive _ _) (by ipra_pos)
    (half _ _) (principal_centre_cap q J (succ t) z _ (num 40) (num 10) _
      hq (by ipra_pos) (by ipra_pos) pos (by ipra_le!) (margin_fit J))
    data.andE₂.andE₂.andE₁ (gap _ _ _ hp)

#print axioms geometry
#print axioms retained
#print axioms principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightMargin
