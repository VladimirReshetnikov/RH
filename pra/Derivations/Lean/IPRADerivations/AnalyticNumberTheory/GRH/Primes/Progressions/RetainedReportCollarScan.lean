import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOffAxisBandDecision
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportPrecision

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
open RetainedAxisReportCollar (outsideAxis outsideRadius outside_radius_of_precision leftMinimumOutsideAxis)
open RetainedOffAxisBandDecision (outsideBand minimum_of_outside)
open CountedGridResolutionTerm (resolutionT)
open PrincipalRightGridFormula (denominatorT firstT)
open RightGridVertexMargin (liftGrid activeVertexContext)
open OneSidedReportScaleTerms (reportJT reportLT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def remainingWith (q J L : PTm n)
    (outside : PTm (n+2) → PTm (n+2) → PTm (n+2) → Fm PTm (n+2)) : Fm PTm n :=
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  .all (.all (lt (var 1) (up (succ (num 4*S))) ⟶
    lt (var 0) (up (succ (two*H*S))) ⟶ le (up (firstT q L H D)) (var 1) ⟶
    lt (var 1) (up S+up (excess q J L)) ⟶
    outside (up S) (var 1) (var 0) ⟶
    minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)))

/-- Check the original minimum on the active strip outside both paid collars. -/
def remaining (q J L : PTm n) : Fm PTm n :=
  remainingWith q J L fun S i j =>
    outsideAxis (liftGrid q) (liftGrid J) (liftGrid L) S i j ⋏
    outsideBand (liftGrid q) (liftGrid J) (liftGrid L) S i j

/-- At the original report precision, the axis condition is purely geometric. -/
def remainingAfterAxisPayment (N y q : PTm n) : Fm PTm n :=
  let J := reportJT q y
  let L := reportLT N
  remainingWith q J L fun S i j =>
    outsideRadius (liftGrid q) (liftGrid J) S i j ⋏
    outsideBand (liftGrid q) (liftGrid J) (liftGrid L) S i j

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
  unfold remaining remainingWith at h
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

/-- The original counted clock discharges the axis precision on every
active vertex, with the same bound at every ordinate and ordinal. -/
theorem remaining_of_axis_paid (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingAfterAxisPayment N y q) :
    Γ ⊢[PRAAx] remaining q (reportJT q y) (reportLT N) := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  let Δ := lt (var 1) (up S+up (excess q J L)) :: activeVertexContext q L H D Γ
  have hJ : up J = reportJT (up q) (up y) := by
    simp only [up, J, Syn.shift, OneSidedReportScaleTerms.subst_reportJT]
  have hL : up L = reportLT (up N) := by
    simp only [up, L, Syn.shift, OneSidedReportScaleTerms.subst_reportLT]
  have pos : Δ ⊢[PRAAx] le one (up q) := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk
  have paid : Δ ⊢[PRAAx] RetainedAxisReportCollar.precisionPays (up q) (up J) (up L) := by
    rw [hJ,hL]
    exact RetainedAxisReportPrecision.precision_pays (up q) (up y) (up N) pos
  refine .allI (.allI (.impI (.impI (.impI (.impI (.impI ?_))))))
  unfold remainingAfterAxisPayment remainingWith at h
  have col : Δ ⊢[PRAAx] lt (var 1) (up (succ (num 4*S))) := hyp2.wk
  have row : Δ ⊢[PRAAx] lt (var 0) (up (succ (two*H*S))) := Prf.hyp1.wk
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) (var 1) := Prf.hyp0.wk
  have tail : Δ ⊢[PRAAx] lt (var 1) (up S+up (excess q J L)) := Prf.hyp0
  have test : Δ ⊢[PRAAx] (outsideRadius (up q) (up J) (up S) (var 1) (var 0) ⋏
      outsideBand (up q) (up J) (up L) (up S) (var 1) (var 0)) ⟶
      minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0) :=
    (((h.allOpen.allOpen.wk.wk.wk.wk.impE col).impE row).impE first).impE tail
  let guard := outsideAxis (up q) (up J) (up L) (up S) (var 1) (var 0) ⋏
    outsideBand (up q) (up J) (up L) (up S) (var 1) (var 0)
  have outside : guard :: Δ ⊢[PRAAx] guard := Prf.hyp0
  exact test.wk.impE (.andI
    (outside_radius_of_precision (up q) (up J) (up L) (up S) (var 1) (var 0) paid.wk outside.andE₁)
    outside.andE₂)

/-- Accept the original retained report after checking the residual
with its axis precision discharged. -/
theorem report_accepted_after_axis_payment (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingAfterAxisPayment N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted N y q hq (remaining_of_axis_paid N y q hq h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportCollarScan
