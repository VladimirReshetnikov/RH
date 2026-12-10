import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreStage

/-!
# The last stage as a program of the datum

The continuation reads its last stage as a program `T : PTm 1` of the datum, at `scalarAt T x`
(`ModelJoinTop`, `AgreementEndpointCentre`). `LastCentreStage.lastStage ctr N x ρ e F` is a term in
the datum `x` and in `N`, `ρ`, `e`, `F`; for programs `N`, `ρ`, `e`, `F : PTm 1` of the datum:

* `lastStageProgram ctr N ρ e F : PTm 1`: the last stage as a program;
* `last_stage_program_at`: `scalarAt (lastStageProgram ctr N ρ e F) x` is
  `lastStage ctr (scalarAt N x) x (scalarAt ρ x) (scalarAt e x) (scalarAt F x)` (an equality of
  terms);
* `stage_gap_of_eq`, `stage_next_of_eq`: for any program `T` whose value at `x` is the last stage,
  the stage `T(x)` has the gap (if the stage `0` has it) and the stage `T(x) + 1` fails it (if the
  search stops before `N`): the hypotheses `gap`, `next` of
  `LastCentreGeometry.join_stage_conditions` and `LastCentreJoin.last_centre_sign_join`.

Hypotheses: `start` (the gap at the stage `0`) and `passed` (`lastStage < N`). Not proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreProgram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub)
open SignedGammaWindowSelection.Grid (scalarAt)
open BoxRightmostGap (gapAbove)
open LastCentreStage (gapData lastStage last_stage_gap last_stage_next)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The last stage as a program of the datum `var 0`. -/
def lastStageProgram (ctr : PTm 2) (N ρ e F : PTm 1) : PTm 1 := lastStage ctr N (var 0) ρ e F

theorem last_stage_program_at (ctr : PTm 2) (N ρ e F : PTm 1) (x : PTm n) :
    scalarAt (lastStageProgram ctr N ρ e F) x =
      lastStage ctr (scalarAt N x) x (scalarAt ρ x) (scalarAt e x) (scalarAt F x) := by
  simp [lastStageProgram, lastStage, gapData, scalarAt, LeanProofs.IPRA.Search.mu]

/-- **The gap at the last stage read by a program.** -/
theorem stage_gap_of_eq (ctr : PTm 2) (T : PTm 1) (N x ρ e F : PTm n)
    (hT : scalarAt T x = lastStage ctr N x ρ e F)
    (start : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 ctr zero x) ρ)) e F) :
    Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 ctr (scalarAt T x) x) ρ)) e F :=
  hT ▸ last_stage_gap ctr N x ρ e F start

/-- **The failure of the gap after the last stage read by a program.** -/
theorem stage_next_of_eq (ctr : PTm 2) (T : PTm 1) (N x ρ e F : PTm n)
    (hT : scalarAt T x = lastStage ctr N x ρ e F)
    (passed : Γ ⊢[PRAAx] lt (lastStage ctr N x ρ e F) N) :
    Γ ⊢[PRAAx] neg (gapAbove (fstT (qsub (inst2 ctr (succ (scalarAt T x)) x) ρ)) e F) :=
  hT ▸ last_stage_next ctr N x ρ e F passed

#print axioms last_stage_program_at
#print axioms stage_gap_of_eq
#print axioms stage_next_of_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreProgram
