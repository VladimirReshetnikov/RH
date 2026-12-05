import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallOrdinateBandDispatch
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalRightJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportLeftFrontier
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRightStripScan
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedLocalAxisReport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedLowOrdinateReport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallCharacterBandDispatch
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.FiveCharacterBandDispatch
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.FourUnitCompositeBandDispatch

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
open PrincipalRightGridFormula (denominatorT denominator_positive firstT subst_denominatorT)
open RetainedOriginalUniformCollar (widthDenominator minimum)
open RetainedReportLeftFrontier (firstCovered minimum_from_first)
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

private abbrev PointTest (k : ℕ) := PTm k → PTm k → PTm k → PTm k → PTm k → PTm k → PTm k → Fm PTm k

private def remainingWhere (N y q : PTm n) (point : PointTest (n+2)) : Fm PTm n :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  .all (.all (lt (var 1) (up (succ (num 4*S))) ⟶
    lt (var 0) (up (succ (two*H*S))) ⟶ le (up (firstT q L H D)) (var 1) ⟶
    lt (var 1) (firstCovered (up q) (up J) (up S)) ⟶
      point (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)))

/-- The remaining original retained test ends at the first column
certified by the all-character collar. -/
def remainingReport (N y q : PTm n) := remainingWhere N y q minimumAt

/-- The original frontier-restricted test also omits the modulus-only
axis disk that was certified independently in the height-zero chart. -/
def remainingOutsideAxis (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  RetainedLocalAxisReport.outside Q J S i j ⟶ minimumAt Q J D S H i j

/-- Each vertex before the frontier must also lie outside both of the
regions certified independently on the fixed ordinate charts. -/
def remainingOutsideLowBand (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  (RetainedLocalAxisReport.outside Q J S i j ⋏ RetainedLowOrdinateReport.outside Q J S i j) ⟶ minimumAt Q J D S H i j

/-- In the three two-residue moduli the remaining grid also omits
the fixed near-real band across its entire horizontal extent. -/
def remainingOutsideSmallBand (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  ((RetainedLocalAxisReport.outside Q J S i j ⋏ RetainedLowOrdinateReport.outside Q J S i j) ⋏
    SmallCharacterBandDispatch.outside Q S H j) ⟶ minimumAt Q J D S H i j

/-- Apply the modulus-specific integer width in the fixed real chart. -/
def remainingOutsideExactSmallBand (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  ((RetainedLocalAxisReport.outside Q J S i j ⋏ RetainedLowOrdinateReport.outside Q J S i j) ⋏
    SmallCharacterBandDispatch.outsideExact Q S H j) ⟶ minimumAt Q J D S H i j


private def precedingBands (q J S H i j : PTm n) : Fm PTm n :=
  ((RetainedLocalAxisReport.outside q J S i j ⋏ RetainedLowOrdinateReport.outside q J S i j) ⋏
    SmallCharacterBandDispatch.outsideExact q S H j) ⋏ FiveCharacterBandDispatch.outside q S H j

/-- The retained frontier excludes the original modulus-five band in addition
to the two-unit and general regions. -/
def remainingOutsideFourUnitBand (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  precedingBands Q J S H i j ⟶ minimumAt Q J D S H i j

/-- Apply the composite four-unit bands at the same original grid points. -/
def remainingOutsideFourUnitBands (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  (precedingBands Q J S H i j ⋏ FourUnitCompositeBandDispatch.outside Q S H j) ⟶ minimumAt Q J D S H i j

/-- On the seven certified moduli the original retained tests need only
check ordinates outside the common signed band of width 2⁻⁹⁴. -/
def remainingOutsideSmallOrdinate (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  ((RetainedLocalAxisReport.outside Q J S i j ⋏ RetainedLowOrdinateReport.outside Q J S i j) ⋏
    SmallOrdinateBandDispatch.outside Q S H j) ⟶ minimumAt Q J D S H i j

def remainingOutsideWideOrdinate (N y q : PTm n) := remainingWhere N y q fun Q J D S H i j =>
  ((RetainedLocalAxisReport.outside Q J S i j ⋏ RetainedLowOrdinateReport.outside Q J S i j) ⋏
    SmallOrdinateBandDispatch.outsideWide Q S H j) ⟶ minimumAt Q J D S H i j

/-- Fill the retained portion between the exact integer cutoff and one,
using the original Taylor and logarithm stages at every ordinate. -/
theorem strict_left_of_remaining (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingReport N y q) :
    Γ ⊢[PRAAx] strictLeftMinimum q (reportJT q y) (reportLT N) := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  let Q := up q
  let J' := reportJT Q (up y)
  let H' := J'+num 8
  let D' := resolutionT Q (reportLT (up N)) H'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let F := firstCovered Q (up J) (up S)
  let Δ := lt i (up S) :: activeVertexContext q L H D Γ
  let Ω := le F i :: Δ
  have hJ : up J = J' := by simp only [up,J,J',Q,Syn.shift,subst_reportJT]
  have hL : up L = reportLT (up N) := by simp only [up,L,Syn.shift,subst_reportLT]
  have hH : up H = H' := by
    simpa only [up,H,H',Syn.shift,PTm.subst_add,PTm.subst_num] using congrArg (fun z => z+num 8) hJ
  have hD : up D = D' := by
    calc
      up D = resolutionT Q (up L) (up H) := by
        simp only [up,D,Q,Syn.shift,PrincipalTaylorPrescribedAcceptance.subst_resolutionT]
      _ = D' := by simp only [D',hL,hH]
  have hS : Γ ⊢[PRAAx] le one S := denominator_positive _ _ _ _ hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (unit_positive _)
  have pos : Ω ⊢[PRAAx] le one Q := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk.wk
  have scalePos : Ω ⊢[PRAAx] le one (up S) := (Order.shift_one_le (Order.shift_one_le hS)).wk.wk.wk.wk.wk
  refine .allI (.allI (.impI (.impI (.impI (.impI ?_)))))
  unfold remainingReport at h
  have col : Δ ⊢[PRAAx] lt i (up (succ (num 4*S))) := hyp2.wk
  have row : Δ ⊢[PRAAx] lt j (up (succ (two*H*S))) := Prf.hyp1.wk
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) i := Prf.hyp0.wk
  have tested := ((h.allOpen.allOpen.wk.wk.wk.wk.impE col).impE row).impE first
  refine (lt_or_le i F).orE (tested.wk.impE Prf.hyp0) ?_
  have row' : Ω ⊢[PRAAx] le j (two*up H*up S) := by
    apply Order.le_of_lt_succ
    simpa only [up,Syn.shift,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ] using row.wk
  have vertical : Ω ⊢[PRAAx] le j (two*(up S*H')) := by
    rw [← hH]
    exact le_congr (.eqRefl _) (by ipra_ring) row'
  have covered : Ω ⊢[PRAAx] le (firstCovered Q J' (up S)) i := by
    rw [← hJ]
    exact Prf.hyp0
  have left : Ω ⊢[PRAAx] le i (up S) := le_of_lt Prf.hyp1
  change Ω ⊢[PRAAx] minimumAt Q (up J) (up D) (up S) (up H) i j
  rw [hJ,hD,hH]
  exact minimum_from_first Q (up y) (up N) (up S) i j pos scalePos vertical covered left

/-- The original retained report only needs columns before the exact
first covered column. -/
theorem report_accepted_of_remaining (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingReport N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted N y q hq (strict_left_of_remaining N y q hq h)

private theorem refine_points (N y q : PTm n) (source target : PointTest (n+2)) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingWhere N y q source)
    (step : ∀ {Θ : List (Fm PTm (n+2))} (S i j : PTm (n+2)),
      let Q := liftGrid q
      let J := reportJT Q (liftGrid y)
      let H := J+num 8
      let D := resolutionT Q (reportLT (liftGrid N)) H
      (Θ ⊢[PRAAx] le one Q) → (Θ ⊢[PRAAx] le one S) → (Θ ⊢[PRAAx] le S (two*i)) →
      (Θ ⊢[PRAAx] le i (num 4*S)) → (Θ ⊢[PRAAx] le j (two*(S*H))) →
      (Θ ⊢[PRAAx] source Q J D S H i j) → (Θ ⊢[PRAAx] target Q J D S H i j)) :
    Γ ⊢[PRAAx] remainingWhere N y q target := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  let Q := up q
  let J' := reportJT Q (up y)
  let H' := J'+num 8
  let D' := resolutionT Q (reportLT (up N)) H'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let F := firstCovered Q (up J) (up S)
  let Δ := lt i F :: activeVertexContext q L H D Γ
  have hJ : up J = J' := by simp only [up,J,J',Q,Syn.shift,subst_reportJT]
  have hL : up L = reportLT (up N) := by simp only [up,L,Syn.shift,subst_reportLT]
  have hH : up H = H' := by
    simpa only [up,H,H',Syn.shift,PTm.subst_add,PTm.subst_num] using congrArg (fun z => z+num 8) hJ
  have hD : up D = D' := by
    calc
      up D = resolutionT Q (up L) (up H) := by
        simp only [up,D,Q,Syn.shift,PrincipalTaylorPrescribedAcceptance.subst_resolutionT]
      _ = D' := by simp only [D',hL,hH]
  have hS : Γ ⊢[PRAAx] le one S := denominator_positive _ _ _ _ hq
    (QuarticTaylorBudgets.strictBinaryLength_positive (two*N)) (unit_positive _)
  have pos : Δ ⊢[PRAAx] le one Q := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk
  have scalePos : Δ ⊢[PRAAx] le one (up S) := (Order.shift_one_le (Order.shift_one_le hS)).wk.wk.wk.wk
  refine .allI (.allI (.impI (.impI (.impI (.impI ?_)))))
  have col : Δ ⊢[PRAAx] lt i (up (succ (num 4*S))) := hyp2.wk
  have row : Δ ⊢[PRAAx] lt j (up (succ (two*H*S))) := Prf.hyp1.wk
  have first : Δ ⊢[PRAAx] le (up (firstT q L H D)) i := Prf.hyp0.wk
  have before : Δ ⊢[PRAAx] lt i F := Prf.hyp0
  have tested := (((h.allOpen.allOpen.wk.wk.wk.wk.impE col).impE row).impE first).impE before
  have hl : Δ ⊢[PRAAx] le (up S) (two*i) := by
    have first' : Δ ⊢[PRAAx] le (firstT Q (up L) (up H) (up D)) i := by
      simpa only [Q,up,Syn.shift,PrincipalRightGridFormula.subst_firstT] using first
    simpa only [S,Q,up,Syn.shift,subst_denominatorT] using
      PrincipalRightGridFormula.denominator_le_of_active Q (up L) (up H) (up D) i first'
  have hr : Δ ⊢[PRAAx] le i (num 4*up S) := by
    apply Order.le_of_lt_succ
    simpa only [up,Syn.shift,PTm.subst_mul,PTm.subst_num,PTm.subst_succ] using col
  have row' : Δ ⊢[PRAAx] le j (two*up H*up S) := by
    apply Order.le_of_lt_succ
    simpa only [up,Syn.shift,PTm.subst_mul,PTm.subst_zero,PTm.subst_succ] using row
  have vertical : Δ ⊢[PRAAx] le j (two*(up S*H')) := by
    rw [← hH]
    exact le_congr (.eqRefl _) (by ipra_ring) row'
  have evidence : Δ ⊢[PRAAx] source Q J' D' (up S) H' i j := by
    rw [← hJ,← hD,← hH]
    exact tested
  change Δ ⊢[PRAAx] target Q (up J) (up D) (up S) (up H) i j
  rw [hJ,hD,hH]
  exact step (up S) i j pos scalePos hl hr vertical evidence

/-- The exact integer columns before the frontier need only be tested
at points lying strictly outside the local-chart axis disk. -/
theorem remaining_of_outside_axis (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideAxis N y q) : Γ ⊢[PRAAx] remainingReport N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D pos hS hl hr hj other
  have guard : Θ ⊢[PRAAx] le S (num 32*i) := by ipra_le sl hl + 30*sl (zero_le i)
  exact RetainedLocalAxisReport.minimum_of_outside Q (liftGrid y) (liftGrid N) S i j pos hS guard hr hj other

theorem report_accepted_of_outside_axis (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideAxis N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_remaining N y q hq (remaining_of_outside_axis N y q hq h)

/-- The full low-ordinate band may be omitted from the already
frontier- and axis-restricted retained test at the original cutoff. -/
theorem outside_axis_of_low_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideLowBand N y q) : Γ ⊢[PRAAx] remainingOutsideAxis N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D pos hS _ _ hj tested
  refine .impI ?_
  exact RetainedLowOrdinateReport.minimum_of_outside Q (liftGrid y) (liftGrid N) S i j pos.wk hS.wk hj.wk
    (.impI (tested.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)))

theorem report_accepted_of_outside_low_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideLowBand N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_outside_axis N y q hq (outside_axis_of_low_band N y q hq h)

theorem outside_low_band_of_small_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideSmallBand N y q) : Γ ⊢[PRAAx] remainingOutsideLowBand N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D _ hS half right _ tested
  refine .impI ?_
  exact SmallCharacterBandDispatch.minimum_of_outside Q (liftGrid y) (liftGrid N) S i j hS.wk half.wk right.wk
    (.impI (tested.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)))

theorem report_accepted_of_small_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideSmallBand N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_outside_low_band N y q hq (outside_low_band_of_small_band N y q hq h)
theorem outside_low_band_of_exact_small_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideExactSmallBand N y q) : Γ ⊢[PRAAx] remainingOutsideLowBand N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D _ hS half right _ tested
  refine .impI ?_
  exact SmallCharacterBandDispatch.minimum_of_outside_exact Q (liftGrid y) (liftGrid N) S i j hS.wk half.wk right.wk
    (.impI (tested.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)))

theorem report_accepted_of_exact_small_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideExactSmallBand N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_outside_low_band N y q hq (outside_low_band_of_exact_small_band N y q hq h)

theorem exact_small_band_of_four_unit_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideFourUnitBand N y q) : Γ ⊢[PRAAx] remainingOutsideExactSmallBand N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D _ hS half right _ tested
  refine .impI ?_
  exact FiveCharacterBandDispatch.minimum_of_outside Q (liftGrid y) (liftGrid N) S i j hS.wk half.wk right.wk
    (.impI (tested.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)))

theorem report_accepted_of_four_unit_band (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideFourUnitBand N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_exact_small_band N y q hq (exact_small_band_of_four_unit_band N y q hq h)

theorem four_unit_band_of_composite_bands (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideFourUnitBands N y q) : Γ ⊢[PRAAx] remainingOutsideFourUnitBand N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D _ hS half right _ tested
  refine .impI ?_
  exact FourUnitCompositeBandDispatch.minimum_of_outside Q (liftGrid y) (liftGrid N) S i j hS.wk half.wk right.wk
    (.impI (tested.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)))

theorem report_accepted_of_four_unit_bands (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideFourUnitBands N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_four_unit_band N y q hq (four_unit_band_of_composite_bands N y q hq h)

theorem low_band_of_small_ordinate (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideSmallOrdinate N y q) : Γ ⊢[PRAAx] remainingOutsideLowBand N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D _ hS half right _ tested
  refine .impI ?_
  exact SmallOrdinateBandDispatch.minimum_of_outside Q (liftGrid y) (liftGrid N) S i j hS.wk half.wk right.wk
    (.impI (tested.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)))

theorem report_accepted_of_small_ordinate (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideSmallOrdinate N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_outside_low_band N y q hq (low_band_of_small_ordinate N y q hq h)

theorem low_band_of_wide_ordinate (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideWideOrdinate N y q) : Γ ⊢[PRAAx] remainingOutsideLowBand N y q := by
  apply refine_points N y q _ _ hq h
  intro Θ S i j Q J H D _ hS half right _ tested
  refine .impI ?_
  exact SmallOrdinateBandDispatch.minimum_of_outside_wide Q (liftGrid y) (liftGrid N) S i j hS.wk half.wk right.wk
    (.impI (tested.wk.wk.impE (.andI Prf.hyp1 Prf.hyp0)))

theorem report_accepted_of_wide_ordinate (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] remainingOutsideWideOrdinate N y q) :
    Γ ⊢[PRAAx] RetainedCharacterPerronAggregate.reportOrdinalsAccepted N y q :=
  report_accepted_of_outside_low_band N y q hq (low_band_of_wide_ordinate N y q hq h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedStrictLeftReport
