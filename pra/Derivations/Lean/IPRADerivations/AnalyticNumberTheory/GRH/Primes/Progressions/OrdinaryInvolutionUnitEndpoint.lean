import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionShiftEndpoint

/-! Do the analytic work before opening a possible high-stage root.
Only the exclusion of a positive count on the fixed rectangle has
to cross into the extra variable and its seven hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionUnitEndpoint

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive)
open CutTransferCloseSize (gap_small)
open CutTransferCut (HighStageCut)
open GridCoverCut (subst_tower)
open HighStageRootsCut (high_stage_cut_of_left)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionCompactEndpoint (list total short)
open OrdinaryInvolutionContourEndpoint (lengthFloor length_paid)
open OrdinaryInvolutionFixedScale (window compact_count)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionShiftEndpoint (analytic contradiction)
open OrdinaryInvolutionTowerContour (Chart)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRectangleRootSelection (crossingCount)
open RHContourCompactCount (bound)
open RHContourPrincipalCut (subst_crossingCount)
open RHContourShiftContinuation (degree)
open RHContourTowerContext (context count_in_context)
open RHContourTubeMarks (horizontal vertical)
open RHLevelTowerChain (towerLevel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exclude (N y L S X U : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hL : Γ ⊢[PRAAx] le (lengthFloor N y) L) :
    let J := reportJT one y
    let T := num 16*reportLT N
    (Γ ⊢[PRAAx] le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S)) →
    (Γ ⊢[PRAAx] le (S*(J+num 4)) U) →
    (Γ ⊢[PRAAx] neg (le one (crossingCount J S X U (principalRoots towerLevel J L)))) →
    HighStageCut Γ N y one (reportSplitStage one J L) (num 15) (gapDenominator (reportLT N)) := by
  intro J T hX hU no
  have ht := report_length_paid N hN
  have enough := le_trans ht (length_paid N y L hL)
  have gap : Γ ⊢[PRAAx] le ((num 16*reportLT N)*num 15) (gapDenominator (reportLT N)) := by
    ipra_le! with [gap_small _ ht,ht] using [gapDenominator]
  refine high_stage_cut_of_left N y one L _ _ hN (le_refl _) enough (gap_denominator_positive _) gap ?_
  let lift : ∀ {φ}, (Γ.map Fm.shift ⊢[PRAAx] φ) → (context Γ N y L ⊢[PRAAx] φ) :=
    fun h => h.wk.wk.wk.wk.wk.wk.wk
  have pos := count_in_context N y L (Syn.shift S) (Syn.shift X) (Syn.shift U) hN hy hL
    (lift (by simpa [Syn.shift,Fm.shift,T] using hX.shift))
    (lift (by simpa [Syn.shift,Fm.shift,J] using hU.shift))
  refine Prf.impE (lift ?_) pos
  simpa [Syn.shift,Fm.shift,J,neg,subst_tower,subst_crossingCount,subst_principalRoots] using no.shift

def frame (N y L k : PTm n) : Chart n := ⟨reportJT one y,num 16*reportLT N,L,k⟩

/-- An empty contour at report height `y` and resolution indexed by `N`.
The length, edges and count suffice to move between report resolutions. -/
def clearContour (N y L S X U : PTm n) : Fm PTm n :=
  let J := reportJT one y
  let T := num 16*reportLT N
  le (lengthFloor N y) L ⋏
    le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S) ⋏
    le (S*(J+num 4)) U ⋏ neg (le one (crossingCount J S X U (principalRoots towerLevel J L)))

ipra_subst clearContour [lengthFloor, RHContourTowerContext.subst_minimumLength,
  OneSidedReportScaleTerms.subst_reportJT, OneSidedReportScaleTerms.subst_reportLT,
  subst_crossingCount, subst_tower, subst_principalRoots, neg]

open LeanProofs.IPRA.Analysis.GaussianRootScheduleOrder (binary_length_mono)
open LeanProofs.IPRA.Analysis.GaussianExponentialReference (unit_monotone)

/-- Decreasing the requested resolution relaxes the horizontal bound and the
length floor. The height, polynomial, root list and actual contour stay fixed. -/
theorem clear_at_smaller {N M y L S X U : PTm n}
    (hNM : Γ ⊢[PRAAx] le N M) (h : Γ ⊢[PRAAx] clearContour M y L S X U) :
    Γ ⊢[PRAAx] clearContour N y L S X U := by
  let R := num 16*reportLT N
  let T := num 16*reportLT M
  have lengths : Γ ⊢[PRAAx] le (reportLT N) (reportLT M) :=
    binary_length_mono (add_le_add_left two (Order.monus_le_of_le_add
      (le_trans (mul_le_mul_left two hNM) (Common.le_add_monus _ one))))
  have widths : Γ ⊢[PRAAx] le R T := mul_le_mul_left _ lengths
  have bits := binary_length_mono (mul_le_mul_left (num 128) widths)
  have floors : Γ ⊢[PRAAx] le (lengthFloor N y) (lengthFloor M y) :=
    Common.add_le_add (add_le_add_right _ widths) (mul_le_mul_left _ (mul_le_mul_left _
      (unit_monotone (mul_le_mul_left _ (add_le_add_left _ (mul_le_mul_left _
        (Common.succ_le_succ bits)))))))
  refine .andI (le_trans floors h.andE₁) (.andI ?_ h.andE₂.andE₂)
  have positive : Γ ⊢[PRAAx] le one T :=
    Common.one_le_mul _ _ (by ipra_pos) (Foundations.StrictBinaryLength.strictBinaryLength_positive (two*M))
  have left : Γ ⊢[PRAAx] le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S) := h.andE₂.andE₁
  change Γ ⊢[PRAAx] le ((num 16*(two*R))*X) ((num 8*(two*R)+one)*S)
  apply Common.mul_cancel_le positive
  ipra_le 𝔞 R * sl left + 𝔞 S * sl widths

theorem cut_of_contour {N y L S X U : PTm n}
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (h : Γ ⊢[PRAAx] clearContour N y L S X U) :
    HighStageCut Γ N y one (reportSplitStage one (reportJT one y) L)
      (num 15) (gapDenominator (reportLT N)) :=
  exclude N y L S X U hN hy h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂

theorem clear_contour (N y L k K κ Pw B : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hL : Γ ⊢[PRAAx] le (lengthFloor N y) L)
    (late : Γ ⊢[PRAAx] le (frame N y L k).r.split k) :
    let w := window (frame N y L k) K κ Pw
    (Γ ⊢[PRAAx] length Pw ≐ succ (degree w B)) →
    (Γ ⊢[PRAAx] analytic w B) →
    (Γ ⊢[PRAAx] clearContour N y L w.S w.X w.U) := by
  intro w table ready
  let c := frame N y L k
  let M := total c (bound modulus c.J)
  have hT : Γ ⊢[PRAAx] le one c.T :=
    Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid N hN))
  have h8 : Γ ⊢[PRAAx] le (num 8) L :=
    le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) hL
  have hW : Γ ⊢[PRAAx] le (length (list c)) M :=
    le_trans (short c _ (compact_count c h8 late)) (le_add_right _ _)
  have left := (horizontal c.J c.T M (list c) hT hW).andE₂.andE₂.andE₂.andE₁
  have low := (vertical c.J c.T M (list c) hT hW).andE₁
  exact .andI hL (.andI left (.andI low
    (.impI (contradiction c K κ Pw B hT.wk h8.wk late.wk table.wk ready.wk Prf.hyp0))))

theorem high_cut (N y L k K κ Pw B : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hL : Γ ⊢[PRAAx] le (lengthFloor N y) L)
    (late : Γ ⊢[PRAAx] le (frame N y L k).r.split k) :
    let w := window (frame N y L k) K κ Pw
    (Γ ⊢[PRAAx] length Pw ≐ succ (degree w B)) →
    (Γ ⊢[PRAAx] analytic w B) →
    HighStageCut Γ N y one (reportSplitStage one (reportJT one y) L)
      (num 15) (gapDenominator (reportLT N)) := by
  intro w table ready
  exact cut_of_contour hN hy (clear_contour N y L k K κ Pw B hN hL late table ready)

#print axioms clear_at_smaller
#print axioms clear_contour

#print axioms exclude
#print axioms high_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionUnitEndpoint
