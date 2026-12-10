import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferFinal

/-!
# RH from the exclusion of the roots with `1/2 + 1/(16T) − a/G < Re ρ < 1 − 1/W` at one stage

Notation of `CutTransferFinal`: `n = t + 100` (`cutoff`), `T = reportLT n`, the cutoffs
`y ∈ {n, 2n}`, `J = reportJT 1 y`, `a/G = 15/(8·2^g)` (`gapDenominator T`). For each cutoff the
free length term of `CutTransferFinal.rh_of_high_stage_cut` is chosen here as

    `stageLength y = T + cost 1 J · floorBound 1 J (J+8)`,

so that `stageLength y ≥ T` and the stage payment `cost·floorBound ≤ 2·stageLength y` of
`RightHalfFloorCut.high_stage_cut_of_far_left_length` holds. The roots of the principal split of
the modulus one at the stage `reportSplitStage 1 J (stageLength y)` with `Re ρ ≥ 1 − 1/W`
(`W = stripWidth 1 J (J+8)`) are excluded by `RightHalfFloorRoot.right_half_root_absurd`.

## Results

* `stageLength`, `stage_length_report`, `stage_length_eight`, `stage_length_paid`.
* `cut_margin`: `16·T·15 ≤ 8·2^g`.
* `stage_cut`: `HighStageCut unitContext n y 1 (reportSplitStage 1 J (stageLength y)) 15 (8·2^g)`
  from a contradiction in `RightHalfFloorCut.farContext` (an entry of the root list of that stage
  in the enlarged rectangle with `1/2 + 1/(16T) − 15/(8·2^g) < Re ρ < 1 − 1/W`).
* `rh_of_far_left`: **`[] ⊢[PRAAx] RiemannIPRA.RH` from these two contradictions** (`y = n` and
  `y = 2n`).

Not proved here: the two contradictions (hypotheses `hN`, `h2N`): no root of the split of the
stage of `stageLength y` in the enlarged report rectangle with real part strictly between
`1/2 + 1/(16T) − 15/(8·2^g)` and `1 − 1/W`. The stage is fixed by `stageLength`; a larger length
term would serve equally (`high_stage_cut_of_far_left_length`), which matters if the exclusion on
the left needs its own lower bound on the stage.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorFinal

open_ipra
open LeanProofs.IPRA.Analysis
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardExclusion (rectS rectX rectU)
open CutTransferCut (HighStageCut)
open CutTransferCloseSize (gapExponent gap_small)
open CutTransferCloseEndpoint (gapDenominator gap_denominator_positive)
open CutTransferFinal (rh_of_high_stage_cut)
open HighStageRootsCut (stageRoots)
open RightHalfFloorRoot (floorBound)
open RightHalfFloorCut (farContext high_stage_cut_of_far_left_length)
open scoped Fm

/-- The length term of the stage at the cutoff `y`:
`reportLT n + cost 1 J · floorBound 1 J (J+8)`, `J = reportJT 1 y`. -/
def stageLength (y : PTm 1) : PTm 1 :=
  reportLT cutoff+PrincipalPrescribedCofinalComparison.cost one (reportJT one y)*
    floorBound one (reportJT one y) (reportJT one y+num 8)

theorem cutoff_large : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left (num 100) (var 0)

/-- `reportLT n ≤ stageLength y`. -/
theorem stage_length_report (y : PTm 1) :
    unitContext ⊢[PRAAx] le (reportLT cutoff) (stageLength y) := le_add_right _ _

/-- `8 ≤ stageLength y`. -/
theorem stage_length_eight (y : PTm 1) : unitContext ⊢[PRAAx] le (num 8) (stageLength y) :=
  le_trans (report_length_paid cutoff cutoff_large) (stage_length_report y)

/-- The stage payment: `cost 1 J · floorBound 1 J (J+8) ≤ 2·stageLength y`. -/
theorem stage_length_paid (y : PTm 1) :
    unitContext ⊢[PRAAx] le
      (PrincipalPrescribedCofinalComparison.cost one (reportJT one y)*
        floorBound one (reportJT one y) (reportJT one y+num 8)) (two*stageLength y) :=
  le_trans (le_add_left _ (reportLT cutoff))
    (le_of_eq_add (d := stageLength y) (by
      change unitContext ⊢[PRAAx] two*stageLength y ≐ stageLength y+stageLength y
      ipra_ring))

/-- `16·T·15 ≤ 8·2^g`: the margin `15/(8·2^g)` of the cut is at most `1/(16T)`. -/
theorem cut_margin : unitContext ⊢[PRAAx] le ((num 16*reportLT cutoff)*num 15)
    (gapDenominator (reportLT cutoff)) := by
  have h := gap_small (Γ := unitContext) (reportLT cutoff)
    (report_length_paid cutoff cutoff_large)
  change unitContext ⊢[PRAAx] le ((num 16*reportLT cutoff)*num 15)
    (num 8*unit (gapExponent (reportLT cutoff)))
  ipra_le! with [h]

/-- **The cut of the stage of `stageLength y`** from a contradiction for the entries with
`1/2 + 1/(16T) − 15/(8·2^g) < Re ρ < 1 − 1/W`. -/
theorem stage_cut (y : PTm 1)
    (h : farContext unitContext one (reportJT one y) (reportLT cutoff) (rectS cutoff y one)
      (rectX cutoff y one) (rectU cutoff y one) (num 15) (gapDenominator (reportLT cutoff))
      (stageRoots one (reportJT one y) (stageLength y)) ⊢[PRAAx] Fm.bot) :
    HighStageCut unitContext cutoff y one
      (reportSplitStage one (reportJT one y) (stageLength y)) (num 15)
      (gapDenominator (reportLT cutoff)) :=
  high_stage_cut_of_far_left_length cutoff y (stageLength y) (num 15)
    (gapDenominator (reportLT cutoff)) cutoff_large (stage_length_eight y)
    (gap_denominator_positive _) cut_margin (stage_length_paid y) h

/-- **`RiemannIPRA.RH` from the exclusion of the roots strictly between the lowered cut and
`1 − 1/W`**, at the stages of `stageLength n` and `stageLength (2n)`. -/
theorem rh_of_far_left
    (hN : farContext unitContext one (reportJT one cutoff) (reportLT cutoff)
      (rectS cutoff cutoff one) (rectX cutoff cutoff one) (rectU cutoff cutoff one) (num 15)
      (gapDenominator (reportLT cutoff))
      (stageRoots one (reportJT one cutoff) (stageLength cutoff)) ⊢[PRAAx] Fm.bot)
    (h2N : farContext unitContext one (reportJT one (two*cutoff)) (reportLT cutoff)
      (rectS cutoff (two*cutoff) one) (rectX cutoff (two*cutoff) one)
      (rectU cutoff (two*cutoff) one) (num 15) (gapDenominator (reportLT cutoff))
      (stageRoots one (reportJT one (two*cutoff)) (stageLength (two*cutoff))) ⊢[PRAAx] Fm.bot) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_high_stage_cut (stageLength cutoff) (stageLength (two*cutoff))
    (stage_length_report cutoff) (stage_length_report (two*cutoff))
    (stage_cut cutoff hN) (stage_cut (two*cutoff) h2N)

#print axioms stage_cut
#print axioms rh_of_far_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightHalfFloorFinal
