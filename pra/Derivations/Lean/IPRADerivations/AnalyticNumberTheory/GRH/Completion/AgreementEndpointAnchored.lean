import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointChain

/-!
# The agreement form of the anchored continuation for weights with a density read at the base datum

Notation of `NodeJoinPole`: a row program `ρ` of the node and the base datum, a base grid `G`, an
anchor exponent `r`, the normalised weights `scaledBody ν (rhoWeight ρ G r)` and the arguments of
`anchoredStage G r`, on the slack schedule of `stageGrid G` with the constant cap `c`.

* `rho_anchored_agreement`: the hypotheses of `NodeJoinPole.rho_anchored_pole_contradiction` without
  the pole test (`hc`, `witness`) and without the two germ hypotheses that only the test reads
  (`hcan`, `germ`, the bound `B`), concluding the agreement of the window polynomial of the stage
  `T` with the germ `Gm(T,P,x)` on the inner disk `|ζ| ≤ 1/8`, with error `2^-(P ∸ (d+1))`,
  `d = degreeProgram(T,P,x)`. The proof is that of `rho_anchored_pole_contradiction` with
  `NodeJoinChain.pos_taylor_observed_pole_contradiction` replaced by
  `AgreementEndpointChain.pos_taylor_observed_agreement`; the positivity at the stage `T`
  (`rho_final_positive`) is no longer used.

Not proved here (explicit hypotheses of `rho_anchored_agreement`): `hρ`, `hF`, `hsx`; the germs
`germs`, `hC₀`, `initial`, `hC`; `guards`, `nodes`, `logGuards`; `room`, `clock`, `saturation`;
`final`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointAnchored

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step horizon_final)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody sourceReady subst_sourceReady)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowAt subst_windowAt windowProgram gridGuards)
open ActualScheduleFamily (stageGrid at_stage source_ready_stage)
open BlockCoverFloor (scheduleFloor subst_scheduleFloor)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength cap_length_room)
open KernelExpLog (logGuard windowLog)
open KernelNodesStage (stage_arguments_agree)
open AnchoredChainGrid (anchorGrid anchorRoom subst_anchorRoom clockRoom subst_clockRoom anchoredStage
  anchor_source_ready)
open AnchoredChainArguments (anchored_grid_guards)
open OneBlockJoinWindows (anchored_window_le)
open NormalisedJoinStep (scaledBody scaled_nodes)
open NodeSourceChain (positive_terms_prefix)
open NodeJoinWeight (rhoWeight rho_recentring_of_log)
open NodeJoinPole (rho_stage_positive)
open AgreementEndpointChain (pos_taylor_observed_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The agreement at the last stage of the anchored continuation**, for the normalised weights
with a density read at the base datum: `NodeJoinPole.rho_anchored_pole_contradiction` without the
pole test. -/
theorem rho_anchored_agreement (ν : PTm 1) (ρ : PTm 2) (G : Grid) (r : PTm 1) (c : PTm 1)
    (Gm : PTm 3) (T P x A : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ (windowAt (anchoredStage G r) A x) x)
    (hF : Γ ⊢[PRAAx] le (scheduleFloor (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c)) T P zero x) A)
    (hsx : Γ ⊢[PRAAx] sourceReady G x)
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs Gm (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid G) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated G (var 0) (Syn.shift x) ⟶
        windowLog (anchorGrid G r)
          (inst3 (windowProgram (anchoredStage G r) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
            (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x)))
          (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule T
      (logGuard (anchorGrid G r)
        (inst3 (windowProgram (anchoredStage G r) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (taylorRadius (constantCap c) (anchoredStage G r) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))
        (Syn.shift x)))
    (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (clock : Γ ⊢[PRAAx] clockRoom G r x)
    (saturation : Γ ⊢[PRAAx] kernelRoom G T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 Gm zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (scaledBody ν (rhoWeight ρ G r)) (argumentBody (anchoredStage G r))
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (anchoredStage G r) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 Gm zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid G) (capLength c))) T P zero x))
    (hC : Γ ⊢[PRAAx] length (inst3 Gm T P x) ≐ succ (inst3 degreeProgram T P x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid G) (capLength c) x)) P) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer (scaledBody ν (rhoWeight ρ G r)) (argumentBody (anchoredStage G r))
        (inst3 degreeProgram T P x)
        (inst3 (windowProgram (anchoredStage G r) (constantCap c)) T P x) (pairT T x))
      (inst3 Gm T P x) (monus P (succ (inst3 degreeProgram T P x))) := by
  have hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x) := hsx.andE₂.andE₂.andE₁
  refine pos_taylor_observed_agreement (scaledBody ν (rhoWeight ρ G r)) (anchoredStage G r) c
    (capLength c) Gm T P x ?_ ?_ germs ?_ ?_ (.allI (.impI (stage_arguments_agree (anchorGrid G r) _ _ _)))
    (cap_length_room c x) hC₀ initial hC final
  · unfold onSchedule
    ipra_enter [hlt] with [hρ, hv, hF]
      using [subst_positiveTerms, subst_windowAt, subst_scalarAt, subst_scheduleFloor, PTm.subst_zero]
    exact rho_stage_positive ν ρ G r _ _ _ _ (var 0) _ _ hlt hρ hv hF
  · unfold onSchedule
    ipra_enter [hlt] with [hsx, clock] using [subst_sourceReady, subst_clockRoom]
    exact source_ready_stage _ (var 0) _ (anchor_source_ready G r _ hsx clock)
  · unfold onSchedule
    ipra_enter [hlt] with [hsx, clock] using [subst_sourceReady, subst_clockRoom]
    exact anchored_grid_guards G r _ (var 0) _ hsx clock (guards.allOpen.wk.impE hlt)
  · unfold onSchedule
    ipra_enter [hlt, hobs] with [hρ, hF, hsx, clock, room, saturation]
      using [subst_positiveTerms, subst_windowAt, subst_scalarAt, subst_scheduleFloor, PTm.subst_zero,
        subst_sourceReady, subst_clockRoom, subst_anchorRoom, subst_kernelRoom]
    have hunsat := le_trans (mul_le_mul_right _ hlt) saturation
    exact scaled_nodes ν _ _ _ _ _ _ _ _ ((snd_pair _ _).eqTrans (snd_pair _ _).eqSymm)
      (rho_recentring_of_log ρ G r (constantCap c) (capLength c) (var 0) _ (Syn.shift x)
        (positive_terms_prefix ρ _ _ _ (anchored_window_le G r (constantCap c) _ _ _ (succ (var 0)) _ _ hlt hF) hρ)
        hsx (le_congr (.eqRefl _) (at_stage G.shiftNumerator (var 0) (Syn.shift x))
          (guards.allOpen.wk.wk.impE hlt).andE₂.andE₁)
        clock room hunsat (logGuards.allOpen.wk.wk.impE hlt) ((nodes.allOpen.wk.wk.impE hlt).impE hunsat))

#print axioms rho_anchored_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementEndpointAnchored
