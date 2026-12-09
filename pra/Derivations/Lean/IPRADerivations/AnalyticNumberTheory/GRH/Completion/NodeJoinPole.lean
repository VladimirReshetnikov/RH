import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinWeight

/-!
# The anchored pole contradiction for the weights with a density read at the base datum

Notation of `NodeJoinWeight`: a row program `ρ` of the node and the base datum, a base grid `G`, an
anchor exponent `r`, the weights `rhoWeight ρ G r` (density `ρ(i, x)`, Jacobian `1/a_i`, kernel of
`anchoredStage G r` at the stage datum `(t, x)`), and their normalisation
`scaledBody ν (rhoWeight ρ G r)` by `2^(-ν(x))` (`NormalisedJoinStep`). On the slack schedule of
`stageGrid G` (cap `constantCap c`, slack `taylorSlack (constantCap c) (stageGrid G) (capLength c)`)
the anchored windows of all stages are prefixes of the anchored window
`W_A = windowAt (anchoredStage G r) A x` of any bound `A` of the floor of the stage zero
(`OneBlockJoinWindows.anchored_window_le`).

Proved here, as object derivations for free terms:

* `rho_stage_positive`, `rho_final_positive`: the positivity of the normalised weights and of the
  arguments on the window of every stage `t < T` and of the stage `T`, from the positivity of `ρ` on
  `W_A` at `x` alone;
* `rho_anchored_pole_contradiction`: `NormalisedJoinPole.norm_anchored_pole_contradiction` for the
  normalised weights `scaledBody ν (rhoWeight ρ G r)`: the density inputs `density`, `hs`, `hn` of
  `stageGrid G` are replaced by the positivity of `ρ` on one window `W_A` (with the floor bound
  `hF`) and `sourceReady G x`; the per-node recentring comes from `NodeJoinWeight`.

Not proved here (explicit hypotheses of `rho_anchored_pole_contradiction`): `hρ`, `hF`, `hsx`; the
germs `germs`, `hC₀`, `initial`, `hC`, `hcan`, `germ`; `guards` (of `stageGrid G`), `nodes`,
`logGuards`; `room` (`anchorRoom`), `clock` (`clockRoom`), `saturation`; `final`; the pole test `hc`,
`witness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step horizon_final)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody sourceReady subst_sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowAt subst_windowAt windowProgram gridGuards)
open ActualScheduleFamily (stageGrid at_stage source_ready_stage)
open BlockCoverFloor (scheduleFloor subst_scheduleFloor)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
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
open NormalisedJoinStep (scaledBody scaled_positive_terms scaled_nodes)
open NodeSourceChain (positive_terms_prefix)
open NodeJoinChain (stagePositive pos_taylor_observed_pole_contradiction)
open NodeJoinWeight (rhoWeight rho_positive rho_recentring_of_log)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Positivity on the schedule -/

/-- **Positivity of the stage `t < T`** of the normalised weights from the positivity of `ρ` on
`W_A`. -/
theorem rho_stage_positive (ν : PTm 1) (ρ : PTm 2) (G : Grid) (r : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (T P t x A : PTm n) (ht : Γ ⊢[PRAAx] lt t T)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ (windowAt (anchoredStage G r) A x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] stagePositive (scaledBody ν (rhoWeight ρ G r)) (anchoredStage G r)
      (windowProgram (anchoredStage G r) cap) (demand cap extra) t (horizon (demand cap extra) T P (succ t) x) x := by
  have hN : Γ ⊢[PRAAx] le (inst3 (windowProgram (anchoredStage G r) cap) t
      (ap3 (demand cap extra) t (horizon (demand cap extra) T P (succ t) x) x) x) (windowAt (anchoredStage G r) A x) :=
    le_congr (congrInst3 (windowProgram (anchoredStage G r) cap) (.eqRefl t)
        (horizon_step (demand cap extra) T P t x ht) (.eqRefl x)) (.eqRefl _)
      (anchored_window_le G r cap extra T P t x A (le_of_lt ht) hF)
  have p := rho_positive ρ G r _ t x (positive_terms_prefix ρ _ _ x hN hρ) hv
  exact .andI (scaled_positive_terms ν _ _ _ p.andE₁) p.andE₂

/-- **Positivity of the stage `T`** at the final demand `P`. -/
theorem rho_final_positive (ν : PTm 1) (ρ : PTm 2) (G : Grid) (r : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (T P x A : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ (windowAt (anchoredStage G r) A x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (hF : Γ ⊢[PRAAx] le (scheduleFloor cap extra T P zero x) A) :
    Γ ⊢[PRAAx] positiveTerms (scaledBody ν (rhoWeight ρ G r)) (inst3 (windowProgram (anchoredStage G r) cap) T P x)
        (pairT T x) ⋏
      positiveTerms (argumentBody (anchoredStage G r)) (inst3 (windowProgram (anchoredStage G r) cap) T P x)
        (pairT T x) := by
  have hN : Γ ⊢[PRAAx] le (inst3 (windowProgram (anchoredStage G r) cap) T P x) (windowAt (anchoredStage G r) A x) :=
    le_congr (congrInst3 (windowProgram (anchoredStage G r) cap) (.eqRefl T)
        (horizon_final (demand cap extra) T P x) (.eqRefl x)) (.eqRefl _)
      (anchored_window_le G r cap extra T P T x A (le_refl T) hF)
  have p := rho_positive ρ G r _ T x (positive_terms_prefix ρ _ _ x hN hρ) hv
  exact .andI (scaled_positive_terms ν _ _ _ p.andE₁) p.andE₂

/-! ### The pole contradiction -/

/-- **The anchored pole contradiction for the normalised weights with a density read at the base
datum.** The hypotheses of `NormalisedJoinPole.norm_anchored_pole_contradiction` with the density
inputs replaced by the positivity of `ρ` on one anchored window `W_A` above the floor of the stage
zero, and `sourceReady G x`. -/
theorem rho_anchored_pole_contradiction (ν : PTm 1) (ρ : PTm 2) (G : Grid) (r : PTm 1) (phase : PTm 2) (c : PTm 1)
    (Gm : PTm 3) (T P x B A : PTm n) (φ : Fm PTm n)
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
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 Gm T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 Gm T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid G) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (anchoredStage G r) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (scaledBody ν (rhoWeight ρ G r)) (argumentBody (anchoredStage G r)))
        (inst3 (windowProgram (anchoredStage G r) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x) := hsx.andE₂.andE₂.andE₁
  refine pos_taylor_observed_pole_contradiction (scaledBody ν (rhoWeight ρ G r)) (anchoredStage G r) phase c
    (capLength c) Gm T P x B φ ?_ ?_ germs ?_ ?_ (.allI (.impI (stage_arguments_agree (anchorGrid G r) _ _ _)))
    (cap_length_room c x) hC₀ initial (rho_final_positive ν ρ G r _ _ T P x A hρ hv hF) hC hcan germ final hc witness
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
    have hM := anchored_window_le G r (constantCap c) _ _ _ (succ (var 0)) _ _ hlt hF
    have pos : _ ⊢[PRAAx] le one (scalarAt G.shiftNumerator (Syn.shift x)) :=
      le_congr (.eqRefl _) (at_stage G.shiftNumerator (var 0) (Syn.shift x))
        (guards.allOpen.wk.wk.impE hlt).andE₂.andE₁
    exact scaled_nodes ν _ _ _ _ _ _ _ _ ((snd_pair _ _).eqTrans (snd_pair _ _).eqSymm)
      (rho_recentring_of_log ρ G r (constantCap c) (capLength c) (var 0) _ (Syn.shift x)
        (positive_terms_prefix ρ _ _ _ hM hρ) hsx pos clock room hunsat
        (logGuards.allOpen.wk.wk.impE hlt) ((nodes.allOpen.wk.wk.impE hlt).impE hunsat))

#print axioms rho_stage_positive
#print axioms rho_final_positive
#print axioms rho_anchored_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinPole
