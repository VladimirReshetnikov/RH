import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealJointInduction

/-! Advance the actual real Mellin observation together with the
determinant margin. The local rule sees only earlier margins and the
current observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealJointStep

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleAssembly (initialDemand)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (stageGrid)
open ActualScheduleWindow (windowProgram)
open ChartRecentringGuard (constantCap)
open FinitePolePilotIteration (stageObservation obsCode obs_correct)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open MarginStepInduction (allBelow marginAt)
open MomentCapsSchedule (capLength)
open OneBlockNodesStage (stageDemand stageK)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody)
open RHContourRealClocks (clocks subst_clocks largest subst_largest inputs_at)
open RHContourRealJointInduction (step transfer)
open RHContourRealStep (advance)
open RHContourRealWeights (body)
open SlackScheduleStage (kernelRoom subst_kernelRoom)
open WideCapAssembly (wideGermInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (μ : PTm 2) (c : PTm 1) (G : PTm 3)

abbrev windows := windowProgram (stageGrid g) (constantCap c)
abbrev weight := body g μ
abbrev argument := argumentBody (stageGrid g)
abbrev observationCode := obsCode (weight g μ) (argument g) (windows g c) degreeProgram G

/-- Given the observation along the real path and the determinant
margins through the current center, supply the next margin and the
germ for this transition. -/
def rules (F a b : PTm 2) (T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    stageObservation (weight g μ) (argument g) (windows g c) degreeProgram G (var 0)
      (ap3 (stageDemand g c) (var 0) (stageK g c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x))
        (Syn.shift x)) (Syn.shift x) ⟶
    allBelow F a b (var 0) (Syn.shift x) ⟶
    marginAt F a b (succ (var 0)) (Syn.shift x) ⋏
      wideGermInputs G (constantCap c) (stageDemand g c) (var 0)
        (stageK g c (Syn.shift T) (Syn.shift P) (var 0) (Syn.shift x)) (Syn.shift x))

theorem step_of_rules (F a b : PTm 2) (T P x : PTm n)
    (budget : Γ ⊢[PRAAx] clocks g c T P x) (room : Γ ⊢[PRAAx] kernelRoom g T x)
    (pos : Γ ⊢[PRAAx] positiveTerms μ (largest g c T P x) x)
    (localStep : Γ ⊢[PRAAx] rules g μ c G F a b T P x) :
    Γ ⊢[PRAAx] step (observationCode g μ c G) F a b (stageDemand g c) T P x := by
  unfold step
  ipra_enter [ht,seen,prior] with [budget,room,pos]
    using [subst_clocks,subst_kernelRoom,subst_largest,subst_positiveTerms]
  ipra_scope t sh Δ shifting [T,P,x]
  let k := stageK g c T' P' t x'
  let p := ap3 (stageDemand g c) t k x'
  have observationHere := (obs_correct (weight g μ) (argument g) (windows g c) degreeProgram G t p x').iffMp seen
  have ready := (((localStep.allOpen.wk.wk.wk.impE ht).impE observationHere).impE prior)
  have data := inputs_at g c μ G t T' P' x' ht budget room pos ready.andE₂
  exact .andI ((obs_correct (weight g μ) (argument g) (windows g c) degreeProgram G (succ t) k x').iffMpr
    (advance g μ (constantCap c) (capLength c) G t k x' data observationHere)) ready.andE₁

/-- The initial chart and margin, together with the local rules,
give the actual terminal observation and every real-axis margin. -/
theorem run (F a b : PTm 2) (T P x : PTm n)
    (budget : Γ ⊢[PRAAx] clocks g c T P x) (room : Γ ⊢[PRAAx] kernelRoom g T x)
    (pos : Γ ⊢[PRAAx] positiveTerms μ (largest g c T P x) x)
    (base : Γ ⊢[PRAAx] stageObservation (weight g μ) (argument g) (windows g c) degreeProgram G zero
      (initialDemand (constantCap c) (RHContourRealClocks.extra g c) T P x) x)
    (margin : Γ ⊢[PRAAx] marginAt F a b zero x)
    (localStep : Γ ⊢[PRAAx] rules g μ c G F a b T P x) :
    Γ ⊢[PRAAx] stageObservation (weight g μ) (argument g) (windows g c) degreeProgram G T P x ⋏
      allBelow F a b T x := by
  have result := transfer (observationCode g μ c G) F a b (stageDemand g c) T P x
    ((obs_correct (weight g μ) (argument g) (windows g c) degreeProgram G zero _ x).iffMpr base)
    margin (step_of_rules g μ c G F a b T P x budget room pos localStep)
  exact .andI ((obs_correct (weight g μ) (argument g) (windows g c) degreeProgram G T P x).iffMp result.andE₁)
    result.andE₂

#print axioms step_of_rules
#print axioms run

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealJointStep
