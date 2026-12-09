import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinMoments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoin

/-!
# The anchored pole contradiction for the normalised weights, on the one-block grid

Notation of `SplitChainPole` and `OneBlockJoin`. The anchored quadrature of the base grid `g` with
the anchor `2^r b` has the weights `anchoredWeightBody g r = splitWeightBody (stageGrid g)
(anchoredStage g r)`; its **normalisation** by the program `ν` of the datum is
`scaledBody ν (anchoredWeightBody g r)`: the weight of the node `i` at the stage `t` is multiplied by
`2^(-ν(x))` (`NormalisedJoinStep`).

Proved here, as object derivations for free terms:

* `norm_anchored_pole_contradiction`: `SplitChainPole.anchored_pole_contradiction` for the
  normalised weights. The hypotheses are those of `anchored_pole_contradiction` with the normalised
  weights in `initial`, `hc`, `witness`; the node input `nodes` is required under the
  non-saturation only (the observation of the stage is not used). The per-node kernel recentring of
  the anchored weights (`SplitChainPole.anchored_recentring_of_log`) is transported to the normalised
  weights at the same precision (`NormalisedJoinStep.scaled_nodes`: the factor `2^(-ν(x))` is the same
  at the stages `t` and `t+1`);
* `norm_one_block_contradiction`: `OneBlockJoin.one_block_contradiction` for the normalised weights
  `normJoinWeight ν g s₀ c T P = scaledBody ν (joinWeight g s₀ c T P)`: the density inputs, the grid
  guards, `anchorRoom`, `clockRoom` and the non-saturation are discharged exactly as there.

The demands, windows, degrees, precisions and the grid (in particular the anchor exponent
`r = joinAnchor`) are those of `OneBlockJoin` verbatim: none of them reads the weights, so none reads
`ν`. The normalisation is free to depend on `r`.

Not proved here: the displayed hypotheses of the two theorems.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinPole

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nearRows sourceReady subst_sourceReady argumentBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open ActualScheduleFamily (stageGrid at_stage source_ready_stage)
open BlockCoverDensity (schedule_guards)
open BlockNodesGuard (demand_floor)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt subst_capAt lengthSum)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength cap_length_room)
open KernelExpLog (logGuard windowLog)
open KernelNodesStage (stage_arguments_agree)
open AnchoredChainGrid (anchorGrid anchorRoom subst_anchorRoom clockRoom subst_clockRoom anchoredStage
  anchoredWeightBody anchoredArgumentBody base_ready_of_stage anchor_source_ready)
open AnchoredChainArguments (anchored_grid_guards)
open SplitChainPole (anchored_recentring_of_log)
open ContinuationAssembly (saturatedGrid contSlack contDemand nextDemand firstDemand)
open OneBlockRows (one_block_inputs oneOrder)
open OneBlockJoinClock (clock_room clock_anchor_room anchored_window_top first_window_top clock_grid_room)
open OneBlockJoinWindows (anchored_schedule_density anchored_final_density)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinAnchored joinStage joinWindowProgram joinWeight
  joinArgument joinWindow join_slack_eq join_saturation)
open NormalisedJoinStep (scaledBody scaled_nodes)
open NormalisedJoinMoments (norm_taylor_observed_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The anchored pole contradiction for the normalised weights.** The hypotheses of
`SplitChainPole.anchored_pole_contradiction` with `scaledBody ν (anchoredWeightBody g r)` in
`initial`, `hc`, `witness`, and `nodes` under the non-saturation only. -/
theorem norm_anchored_pole_contradiction (ν : PTm 1) (g : Grid) (r : PTm 1) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs (stageGrid g) (windowProgram (anchoredStage g r) (constantCap c)) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0)
        (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards (stageGrid g) (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (nodes : Γ ⊢[PRAAx] onSchedule T
      (kernelUnsaturated g (var 0) (Syn.shift x) ⟶
        windowLog (anchorGrid g r)
          (inst3 (windowProgram (anchoredStage g r) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
          (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
            (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
            (Syn.shift x)))
          (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule T
      (logGuard (anchorGrid g r)
        (inst3 (windowProgram (anchoredStage g r) (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (taylorRadius (constantCap c) (anchoredStage g r) (var 0) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (succ (nodePrecision (capLength c) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
          (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
          (Syn.shift x)))
        (Syn.shift x)))
    (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (clock : Γ ⊢[PRAAx] clockRoom g r x)
    (saturation : Γ ⊢[PRAAx] kernelRoom g T x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (scaledBody ν (anchoredWeightBody g r)) (anchoredArgumentBody g r)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
        (inst3 (windowProgram (anchoredStage g r) (constantCap c)) zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x) x)
      (horizon (demand (constantCap c) (taylorSlack (constantCap c) (stageGrid g) (capLength c))) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g) (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (scaledBody ν (anchoredWeightBody g r)) (anchoredArgumentBody g r))
        (inst3 (windowProgram (anchoredStage g r) (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have hsx := base_ready_of_stage g T x hs
  refine norm_taylor_observed_pole_contradiction ν (stageGrid g) (anchoredStage g r) phase c (capLength c) G T P x B φ
    density ?_ germs ?_ ?_ (.allI (.impI (stage_arguments_agree (anchorGrid g r) _ _ _))) (cap_length_room c x)
    hC₀ initial hs hn hs.andE₂.andE₂.andE₁ hC hcan germ final hc witness
  · unfold onSchedule; ipra_enter [hlt] with [hsx, clock] using [subst_sourceReady, subst_clockRoom]
    exact source_ready_stage _ (var 0) _ (anchor_source_ready g r _ hsx clock)
  · unfold onSchedule; ipra_enter [hlt] with [hsx, clock] using [subst_sourceReady, subst_clockRoom]
    exact anchored_grid_guards g r _ (var 0) _ hsx clock (guards.allOpen.wk.impE hlt)
  · unfold onSchedule; ipra_enter [hlt, hobs] with [clock, room, saturation] using [subst_clockRoom, subst_anchorRoom, subst_kernelRoom]
    have hunsat := le_trans (mul_le_mul_right _ hlt) saturation
    exact scaled_nodes ν _ _ _ _ _ _ _ _ ((snd_pair _ _).eqTrans (snd_pair _ _).eqSymm)
      (anchored_recentring_of_log g r (constantCap c) (capLength c) (var 0) _ (Syn.shift x) _
        (density.allOpen.wk.wk.impE hlt) (guards.allOpen.wk.wk.impE hlt) clock room hunsat
        (logGuards.allOpen.wk.wk.impE hlt) ((nodes.allOpen.wk.wk.impE hlt).impE hunsat))

/-- The normalised weight body of the joined anchored quadrature. -/
abbrev normJoinWeight (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  scaledBody ν (joinWeight g s₀ c T P)

/-- **The anchored continuation on the one-block grid, normalised.** `one_block_contradiction` with
the normalised weights in `initial`, `hc`, `witness`, and the node input under the non-saturation
only. -/
theorem norm_one_block_contradiction (ν : PTm 1) (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2) (G : PTm 3)
    (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P) (le one M) (joinWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs g s₀ c T P)) (lift (oneOrder (saturatedGrid g T) (joinBound g c T P))) M)
      (joinWindow g s₀ c T P x) x)
    -- (ii) the germs
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (normJoinWeight ν g s₀ c T P) (joinArgument g s₀ c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (joinWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (hC : Γ ⊢[PRAAx] length (inst3 G (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G (scalarAt T x) (scalarAt P x) x) (num 4) one B one)
    -- (iii) the node comparison at the anchor
    (nodes : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (kernelUnsaturated (joinGrid g s₀ c T P) (var 0) (Syn.shift x) ⟶
        windowLog (joinAnchored g s₀ c T P)
          (inst3 (joinWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x))
            (Syn.shift x))
          (succ (nodePrecision (capLength c) (nextDemand g c T P x)
            (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
          (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (logGuard (joinAnchored g s₀ c T P)
        (inst3 (joinWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
        (taylorRadius (constantCap c) (joinStage g s₀ c T P) (var 0) (nextDemand g c T P x) (Syn.shift x))
        (succ (nodePrecision (capLength c) (nextDemand g c T P x)
          (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
        (Syn.shift x)))
    -- (iv) the pole test
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (joinWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (normJoinWeight ν g s₀ c T P) (joinArgument g s₀ c T P))
        (inst3 (joinWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x)) :
    Γ ⊢[PRAAx] φ := by
  let G₀ := joinGrid g s₀ c T P
  let B₀ := joinBound g c T P
  let S₀ := saturatedGrid g T
  have inputs := one_block_inputs S₀ (joinInputs g s₀ c T P) B₀ M x srcF srcG unitAtNodes scalar hv
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x
  have rowsA := ActualLaplaceFloor.near_prefix _ _ _ x
    (anchored_window_top S₀ s₀ B₀ _ x (le_refl _)) inputs.andE₂.andE₁
  have last := anchored_final_density G₀ (joinAnchor g s₀ c T P) (constantCap c)
    (contSlack g c) (scalarAt T x) (scalarAt P x) x _ inputs.andE₁ rowsA hF
  have main := norm_anchored_pole_contradiction (Γ := Γ) ν G₀ (joinAnchor g s₀ c T P) phase c G
    (scalarAt T x) (scalarAt P x) x B φ
  rw [join_slack_eq] at main
  exact main
    (anchored_schedule_density G₀ (joinAnchor g s₀ c T P) (constantCap c)
      (contSlack g c) (scalarAt T x) (scalarAt P x) x _ inputs.andE₁ rowsA hF)
    germs
    (schedule_guards G₀ (constantCap c) (contSlack g c) (scalarAt T x) (scalarAt P x) x inputs.andE₁
      (ActualLaplaceFloor.near_prefix _ _ _ x (first_window_top S₀ s₀ B₀ _ x hF) inputs.andE₂.andE₁)
      (clock_grid_room S₀ s₀ B₀ _ x hu hF))
    nodes logGuards (clock_anchor_room S₀ s₀ B₀ x) (clock_room S₀ s₀ B₀ x)
    (join_saturation g s₀ c T P x hv) hC₀ initial last.andE₁ last.andE₂ hC hcan germ final hc witness

#print axioms norm_anchored_pole_contradiction
#print axioms norm_one_block_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinPole
