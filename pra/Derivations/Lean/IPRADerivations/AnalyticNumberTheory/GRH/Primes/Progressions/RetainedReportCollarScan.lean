import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOffAxisBandDecision

/-! The original minimizing-slot report scan needs only vertices
outside both certified neighborhoods. The inverse ordinate height,
the minimizing character, and the original observation precision are
computed from the report data. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportCollarScan

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedReportVertexMinimum (minimumAt)
open RetainedReportRightStripScan (excess)
open RetainedAxisReportCollar (outsideAxis leftMinimumOutsideAxis)
open RetainedOffAxisBandDecision (outsideBand minimum_of_outside)
open CountedGridResolutionTerm (resolutionT)
open PrincipalRightGridFormula (denominatorT firstT)
open RightGridVertexMargin (liftGrid activeVertexContext)
open OneSidedReportScaleTerms (reportJT reportLT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Check the old inequality on precisely the active part of the left
strip that eludes both the real-axis and off-axis center estimates. -/
def remaining (q J L : PTm n) : Fm PTm n :=
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  .all (.all (lt (var 1) (up (succ (num 4*S))) ⟶
    lt (var 0) (up (succ (two*H*S))) ⟶ le (up (firstT q L H D)) (var 1) ⟶
    lt (var 1) (up S+up (excess q J L)) ⟶
    (outsideAxis (up q) (up J) (up L) (up S) (var 1) (var 0) ⋏
     outsideBand (up q) (up J) (up L) (up S) (var 1) (var 0)) ⟶
    minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)))

/-- The two-sided off-axis collar eliminates points from the original
left report scan even after the real-axis region has been removed. -/
theorem axis_complement (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le one L) (h : Γ ⊢[PRAAx] remaining q J L) :
    Γ ⊢[PRAAx] leftMinimumOutsideAxis q J L := by
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  let P := excess q J L
  let Δ := lt (var 1) (up S+up P) :: activeVertexContext q L H D Γ
  let Θ := outsideAxis (up q) (up J) (up L) (up S) (var 1) (var 0) :: Δ
  have hS : Γ ⊢[PRAAx] le one S :=
    PrincipalRightGridFormula.denominator_positive _ _ _ _ hq hL (GaussianCoefficientNameBounds.unit_positive _)
  refine .allI (.allI (.impI (.impI (.impI (.impI (.impI ?_))))))
  unfold remaining at h
  have col : Δ ⊢[PRAAx] lt (var 1) (up (succ (num 4*S))) := hyp2.wk
  have row : Δ ⊢[PRAAx] lt (var 0) (up (succ (two*H*S))) := Prf.hyp1.wk
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) (var 1) := Prf.hyp0.wk
  have tail : Δ ⊢[PRAAx] lt (var 1) (up S+up P) := Prf.hyp0
  have test := (((h.allOpen.allOpen.wk.wk.wk.wk.impE col).impE row).impE first).impE tail
  have pair : Θ ⊢[PRAAx] outsideBand (up q) (up J) (up L) (up S) (var 1) (var 0) ⟶
      minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0) :=
    .impI (test.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0))
  have hH : up H = up J+num 8 := by simp only [up,H,Syn.shift,PTm.subst_add,PTm.subst_num]
  have hD : up D = resolutionT (up q) (up L) (up J+num 8) := by
    simp only [up,D,H,Syn.shift,PTm.subst_add,PTm.subst_num,PrincipalTaylorPrescribedAcceptance.subst_resolutionT]
  have r : Δ ⊢[PRAAx] le (var 0) (two*up H*up S) := by
    apply Order.le_of_lt_succ
    simpa only [up,Syn.shift,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ] using row
  have hj : Δ ⊢[PRAAx] le (var 0) (two*(up S*(up J+num 8))) := by
    rw [← hH]
    exact le_congr (.eqRefl _) (by ipra_ring) r
  change Θ ⊢[PRAAx] minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)
  rw [hH,hD]
  exact minimum_of_outside (up q) (up J) (up L) (up S) (var 1) (var 0)
    (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk.wk
    (Order.shift_one_le (Order.shift_one_le hS)).wk.wk.wk.wk.wk hj.wk
    (by simpa only [hH,hD] using pair)

/-- The canonical retained acceptance predicate follows from the
remaining finite test on the original report moduli and stages. -/
theorem report_accepted (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remaining q (reportJT q y) (reportLT N)) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  RetainedAxisReportCollar.reportOrdinalsAccepted_of_axis_complement N y q hq
    (axis_complement _ _ _ hq (QuarticTaylorBudgets.strictBinaryLength_positive _) h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportCollarScan
