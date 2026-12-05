import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalRightJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRightStripScan

/-! At the two original counted cutoffs the all-character collar and the
strict-right Möbius estimate cover every column at or to the right of one. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedStrictLeftReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open PrincipalPoleOrdinateFloor (height)
open PrincipalRightGridFormula (denominatorT denominator_positive subst_denominatorT)
open RetainedOriginalUniformCollar (widthDenominator minimum)
open RetainedReportRightStripScan
  (excess strictLeftMinimum leftMinimum_of_strict_left right_collar_width reportOrdinalsAccepted_of_left)
open RetainedReportVertexMinimum (minimumAt)
open RightGridVertexMargin (activeVertexContext liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Only the strict-left columns of the original retained grid remain. -/
theorem report_accepted (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] strictLeftMinimum q (reportJT q y) (reportLT N)) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q := by
  apply reportOrdinalsAccepted_of_left N y q hq
  apply leftMinimum_of_strict_left (h := h)
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let P := excess q J L
  let up := @liftGrid n
  let Q := up q
  let Y := up y
  let X := up N
  let J' := reportJT Q Y
  let L' := reportLT X
  let H' := J'+num 8
  let D' := resolutionT Q L' H'
  let S' := denominatorT Q L' H' D'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt i (up S+up P) :: activeVertexContext q L H D Γ
  let Ω := le (up S) i :: Δ
  have hJ : up J = J' := by simp only [up,J,J',Q,Y,Syn.shift,subst_reportJT]
  have hL : up L = L' := by simp only [up,L,L',X,Syn.shift,subst_reportLT]
  have hH : up H = H' := by
    simpa only [up,H,H',Syn.shift,PTm.subst_add,PTm.subst_num] using congrArg (fun z => z+num 8) hJ
  have hD : up D = D' := by
    simp only [up,D,D',Syn.shift,PrincipalTaylorPrescribedAcceptance.subst_resolutionT]
    rw [← hL, ← hH]
    rfl
  have hS : up S = S' := by
    simp only [up,S,S',Syn.shift,subst_denominatorT]
    rw [← hL, ← hH, ← hD]
    rfl
  have hP : up P = excess Q J' L' := by
    unfold P excess
    simp only [up,Syn.shift,subst_denominatorT,PTm.subst_add,PTm.subst_num,GaussianCoefficientNameBounds.subst_unit]
    rw [← hJ, ← hL]
    rfl
  have pos : Ω ⊢[PRAAx] le one Q := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk.wk
  have lengthPos : Ω ⊢[PRAAx] le one L' := QuarticTaylorBudgets.strictBinaryLength_positive (two*X)
  have scalePos : Ω ⊢[PRAAx] le one S' := denominator_positive _ _ _ _ pos lengthPos (unit_positive _)
  refine .impI ?_
  have start : Ω ⊢[PRAAx] le S' i := hS ▸ (show Ω ⊢[PRAAx] le (up S) i from Prf.hyp0)
  have gap : Ω ⊢[PRAAx] lt i (S'+excess Q J' L') :=
    hS ▸ hP ▸ (show Ω ⊢[PRAAx] lt i (up S+up P) from Prf.hyp1)
  have row : Δ ⊢[PRAAx] lt j (up (succ (two*H*S))) := Prf.hyp1.wk
  have row' : Ω ⊢[PRAAx] le j (two*up H*up S) := by
    apply Order.le_of_lt_succ
    simpa only [up,Syn.shift,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ] using row.wk
  have vertical : Ω ⊢[PRAAx] le j (two*(S'*H')) := by
    rw [← hS, ← hH]
    exact le_congr (.eqRefl _) (by ipra_ring) row'
  have power := RetainedOriginalRightJoin.width_le_rate Q Y X pos
  have near := right_collar_width Q J' L' i (widthDenominator Q J') pos lengthPos power start gap
  change Ω ⊢[PRAAx] minimumAt Q (up J) (up D) (up S) (up H) i j
  rw [hJ,hD,hS,hH]
  exact minimum Q Y X S' i j pos scalePos vertical near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedStrictLeftReport
