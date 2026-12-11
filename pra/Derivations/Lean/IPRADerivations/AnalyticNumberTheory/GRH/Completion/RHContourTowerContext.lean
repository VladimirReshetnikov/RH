import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTowerCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferFinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.GridCoverCut

/-! Read the enlarged high-stage root context of the ordinary endpoint
as the inner box for the principal count at level 18480. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTowerContext

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive)
open CutTransferCloseSize (gap_small)
open GaussianCoefficientNameBounds (subst_unit)
open GaussianRationalL1 (rawDen raw_den_positive)
open GridCoverCut (subst_tower subst_costCap)
open HighStageRootsCut (stageRoots leftContext shift_one)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedAcceptance (subst_majorantBits)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedRectangleRootSelection (crossingCount)
open RHContourTowerCount (minimumLength gapBits marginDen cost reserve positive_count)
open RHLevelTowerChain (towerLevel)
open RHRootGuardExclusion (rectS rectX rectU rect_geometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst gapBits [GaussianRootSchedule.subst_binaryLength]
ipra_subst marginDen [subst_majorantBits,subst_tower,subst_unit]
ipra_subst cost [subst_tower,subst_costCap]
ipra_subst minimumLength

private theorem ordinate (J S U a G D p m : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (ha : Γ ⊢[PRAAx] le a G)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (h : Γ ⊢[PRAAx] le (G*(S*p)) (G*(U*D+S*m)+S*(a*D))) :
    Γ ⊢[PRAAx] le p ((J+two)*D+m) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hG hS)
  ipra_le! with [h,mul_le_mul_left G (mul_le_mul_right D hU),mul_le_mul_left S (mul_le_mul_right D ha)]

/-- The original cut loses at most 15/(256T). It still clears the
cut at length 16T. The two enlarged ordinate bounds leave one unit
of room inside the box of height J+3. -/
theorem inner_box (J T S U a G z : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hT : Γ ⊢[PRAAx] le one T)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (room : Γ ⊢[PRAAx] le ((num 256*T)*a) (num 15*G))
    (right : Γ ⊢[PRAAx] lt (realPositive J z) (two*rawDen z+realNegative z))
    (up : Γ ⊢[PRAAx] le (G*(S*imagPositive z))
      (G*(U*rawDen z+S*imagNegative z)+S*(a*rawDen z)))
    (down : Γ ⊢[PRAAx] le (G*(S*imagNegative z))
      (G*(U*rawDen z+S*imagPositive z)+S*(a*rawDen z)))
    (cut : Γ ⊢[PRAAx] lt ((num 8*T+one)*(G*rawDen z)+(num 16*T)*(G*realNegative z))
      ((num 16*T)*(G*realPositive J z+a*rawDen z))) :
    let T' := num 16*T
    Γ ⊢[PRAAx] strictInterior J one zero (J+num 3) z ⋏
      lt ((num 8*T'+one)*rawDen z) ((num 16*T')*rootAbscissa J z) := by
  intro T'
  let D := rawDen z
  let P := realPositive J z
  let N := realNegative z
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  have ha : Γ ⊢[PRAAx] le a G := by
    ipra_le! with [room,mul_le_mul_right a hT,zero_le (Γ := Γ) a]
  have low := ordinate J S U a G D _ _ hG ha hS hU down
  have high := ordinate J S U a G D _ _ hG ha hS hU up
  have sharp : Γ ⊢[PRAAx] lt ((num 8*T'+one)*D+(num 16*T')*N) ((num 16*T')*P) := by
    ipra_cases lt_or_le ((num 8*T'+one)*D+(num 16*T')*N) ((num 16*T')*P) as [ok,bad]
    · exact ok
    · refine le_lt_absurd _ ?_ cut.wk
      ipra_le! with [mul_le_mul_right D room.wk,mul_le_mul_left G bad] using [T',D,N,P]
  have pos : Γ ⊢[PRAAx] lt N P := by
    ipra_cases lt_or_le N P as [ok,bad]
    · exact ok
    · refine le_lt_absurd _ ?_ sharp.wk
      exact le_trans (mul_le_mul_left _ bad) (le_add_left _ _)
  have e : Γ ⊢[PRAAx] P ≐ N+rootAbscissa J z := eq_add_of_le (le_of_lt pos)
  refine .andI (.andI ?_ (.andI right (.andI ?_ ?_))) ?_
  · ipra_le! with [pos] using [N,P]
  · ipra_le! with [low,hD] using [D]
  · ipra_le! with [high,hD] using [D]
  · ipra_le! with [sharp,congrMul (.eqRefl (num 16*T')) e] using [D]

abbrev context (Γ : List (Fm PTm n)) (N y L : PTm n) : List (Fm PTm (n+1)) :=
  leftContext Γ (reportJT one y) (reportLT N) (rectS N y one) (rectX N y one) (rectU N y one)
    (num 15) (gapDenominator (reportLT N)) (stageRoots one (reportJT one y) L)

/-- The crossing-count input on any sufficiently wide and tall contour
in the exact exclusion context consumed by the high-stage reduction. -/
theorem count_in_context (N y L : PTm n) (S X U : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hL : Γ ⊢[PRAAx] le (minimumLength (reportJT one y) (num 16*reportLT N)) L) :
    let J := Syn.shift (reportJT one y)
    let T := num 16*Syn.shift (reportLT N)
    (context Γ N y L ⊢[PRAAx] le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S)) →
    (context Γ N y L ⊢[PRAAx] le (S*(J+num 4)) U) →
    (context Γ N y L ⊢[PRAAx] le one (crossingCount J S X U (principalRoots towerLevel J (Syn.shift L)))) := by
  intro J T hX hU
  let Δ := context Γ N y L
  let t := reportLT N
  let G := gapDenominator t
  let r := stageRoots one (reportJT one y) L
  let z := entry r (var 0)
  let lift : ∀ {φ}, (Γ.map Fm.shift ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] φ) := fun h => h.wk.wk.wk.wk.wk.wk.wk
  have ht := report_length_paid N hN
  have hT : Δ ⊢[PRAAx] le one (Syn.shift t) :=
    lift (Order.shift_one_le (le_trans (by ipra_pos) ht))
  have geo := rect_geometry N y one hN (le_refl one)
  have step : Γ ⊢[PRAAx] le ((num 256*t)*num 15) (num 15*G) := by
    ipra_le! with [gap_small t ht] using [G,gapDenominator]
  have region := inner_box (Γ := Δ) J (Syn.shift t) (Syn.shift (rectS N y one))
    (Syn.shift (rectU N y one)) (Syn.shift (num 15 : PTm n)) (Syn.shift G) z
    (lift (Order.shift_one_le (gap_denominator_positive t))) hT (lift (Order.shift_one_le geo.andE₁))
    (lift (by simpa [Syn.shift,Fm.shift,J] using geo.andE₂.andE₂.shift))
    (lift (by simpa [Syn.shift,Fm.shift] using step.shift))
    Prf.hyp0 Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (length r) := Prf.hyp0.wk.wk.wk.wk.wk.wk
  have er : r = principalRoots one J (Syn.shift L) := by
    simp only [r,stageRoots,shift_one,principalRoots,J]
  rw [er] at live
  unfold z at region
  rw [er] at region
  exact positive_count J (Syn.shift L) T S X U (var 0)
    (lift (by simpa [Syn.shift,Fm.shift,J,subst_tower,subst_majorantBits] using (reserve y hy).shift))
    (lift (by simpa [Syn.shift,Fm.shift,J,T,subst_minimumLength] using hL.shift))
    (by ipra_pos with [hT] using [T,t]) hX hU live region.andE₁ region.andE₂

#print axioms inner_box
#print axioms count_in_context

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTowerContext
