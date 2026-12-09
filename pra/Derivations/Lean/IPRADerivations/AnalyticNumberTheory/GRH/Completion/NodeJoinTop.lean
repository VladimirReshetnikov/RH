import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorJoin

/-!
# The node-source continuation with a fixed anchor (design B)

Notation of `NodeJoinGrid` and `NodeJoinMass`: for a base grid `g` (dyadic clock `v`, near order `j`,
shift `u/v'`, free kernel numerator `j_k`, kernel denominator `w`), a configuration `s₀`, a cap
program `c` and the programs `T`, `P` of the datum:

* `L = blockFloor g s₀`, the cutoff floor of the cofinal near bound at the FIXED order `j + 1`; the
  anchor cutoff `n₀ = L + 2` and the anchor exponent `r = ⌈log₂(L + 1)⌉ ∸ 1` (`fixedExp j s₀`): both
  read `j` and `s₀` only (`NodeJoinGrid.anchor_fixed`, `anchor_cutoff_fixed`, by `rfl`);
* the grid of the continuation `G = nodeGrid g s₀ c T P` (offset `b L`, so the node cutoffs are
  `n₀, n₀ + 1, …`; raised kernel and log clocks; the harmonic horizon paying the windows), the kernel
  grid `anchoredStage G r` (kernels and arguments measured from `2^r b`);
* the density of every node `i` is the node-source density `ρ_i(x)` of `NodeSourceDensity` at the
  fixed order `j + 1`, read at the base datum (`NodeJoinCap.nodeDensityBody`); it does not read the
  demand (`NodeJoinGrid.node_grid_density`);
* the normalised weights `w̃_i(t,x) = ρ_i(x) (1/a_i) κ'_i(t,x) 2^(-ν(x))` (`nodeJoinWeight`) with
  `ν = nodeNorm g s₀ = r + binaryLength(32 (2 + r + C) 2^(64u))`, `C = cap(q, d, J)` the uniform centre
  cap of `s₀` (`NodeJoinCap.centreCap`): `ν` does not read the demand;
* the node window `W(x) = 2^(D_F) 2^r b` (`nodeWindow`), `D_F` the doublings of the demand bound
  `F = joinBound g c T P`: all the anchored windows of the schedule are prefixes of `W(x)`;
* the germ program `nodeSelfGerm g s₀ c T P G'`: the window's own Taylor polynomial at the stage zero,
  the free germs `G'` at the stages `t ≥ 1`.

## The theorem

`node_join_contradiction`: every formula `φ` follows from the hypotheses below. The proof:
positivity of the node densities on `W(x)` (`NodeJoinCap.node_density_window`, i.e.
`NodeSourceWindow.node_positive_window` without the kernel), hence of the weights and arguments at
every stage (`NodeJoinPole.rho_stage_positive`); the per-node recentring of the anchored weights
(`NodeJoinWeight`); the source, clock, anchor, horizon and decay guards of the grid
(`NodeJoinGrid`); the node rows and log guards on the schedule (`OneBlockNodesStage.schedule_nodes`);
the radius-32 cap of the stage-zero self germ from the uniform density cap and the decaying kernel
(`NodeJoinDisk.node_block_cap_window`), giving the germ inputs of the stage zero
(`InitialGermSelf.stage_zero_germ_inputs`); and the anchored pole argument for weights read through
positivity (`NodeJoinPole.rho_anchored_pole_contradiction`).

## What is not proved here (explicit hypotheses of `node_join_contradiction`)

(i) the node source: the source guards `srcF`, `srcG` of `s₀` at `x`; the clock floor
`v(x) ≤ logMin(s₀)(x)` (`clock`); at every node `i` of the window `W(x)` (node cutoffs `k_i ≥ n₀`
above the fixed floor `L`): `1 ≤ M(k_i, x)` (`unitAtNodes`) and the scalar inequality of the cofinal
near bound at the FIXED order `j + 1` (`scalar`, the open analytic input of the near bound);
(ii) the germs: `germsPos` (the wide germ inputs at the stages `0 < t < T(x)`), the stage-one length
`hC₁` and overlap `overlap`, and `hC`, `hcan`, `germ` at the stage `T(x)`;
(iv) the pole test `hc`, `witness` on the normalised node-source quadrature;
(v) `hu`, `hv`, `hw` (`u, v', w ≥ 1`), `final` (the lower bound on `P`), `room`
(`T(x) u w ≤ j_k · 2v'`), `hT` (`T(x) ≥ 1`), `margin` (`2(32u + 2) w ≤ j_k`), `hc1` (`1 ≤ c(0, x)`).

The groups (i) and (v) are satisfiable for free fields (`v` and `logMin(s₀)` are independent free
fields; `j_k` is free, so `room` and `margin` hold for `j_k` large; `M = 1` gives `unitAtNodes`); the
anchor, the floor `L`, the near order and the normalisation do not depend on `c`, `T`, `P`, so no
guard ties the anchor to the demand. The only analytic inputs left on the density side are the
scalar inequalities at the fixed order `j + 1` on cutoffs above the fixed floor.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinTop

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowAt windowProgram)
open ActualScheduleFamily (stageGrid)
open BlockNodesGuard (demand_floor)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack slackOffset)
open SlackScheduleStage (kernelRoom)
open MomentCapsSchedule (capLength)
open ContinuationAssembly (contSlack contDemand nextDemand firstDemand)
open OneBlockJoin (joinBound)
open OneBlockNodesStage (schedule_nodes)
open WindowGuardsPole (final_large)
open DecayCapWindow (decayGuard)
open DecayCapDisk (subst_decayGuard)
open DecayCapJoin (first_demand_step)
open InitialGermSelf (selfGerm stageGerm stage_initial stage_length stage_zero_germ_inputs)
open FreeNumeratorJoin (schedule_from_zero)
open NodeSourceWindow (fixedGrid)
open NodeJoinCap (nodeDensityBody node_density_window)
open NodeJoinPole (rho_anchored_pole_contradiction)
open NodeJoinGrid (fixedExp nodeExp nodeGrid node_grid_floor node_source_ready node_anchor_room node_clock_room
  node_log_clock_paid node_kernel_clock_paid node_schedule_guards node_schedule_horizon)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm node_decay_guard_paid)
open NodeJoinDisk (node_block_cap_window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The data of the continuation -/

/-- **The node window** `W(x) = 2^(D_F) 2^r b`: the anchored window of the demand bound. -/
abbrev nodeWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  windowAt (nodeJoinStage g s₀ c T P) (scalarAt (joinBound g c T P) x) x

/-- The stage-zero self germ of the normalised node-source quadrature. -/
abbrev nodeSelf (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  selfGerm (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
    (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c))

/-- **The germ program**: the self germ at the stage zero, `G'` at the stages `t ≥ 1`. -/
abbrev nodeSelfGerm (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) : PTm 3 :=
  stageGerm (nodeSelf g s₀ c T P) G'

/-- The demand `k₁` of the stage one. -/
abbrev nodeStageOne (g : Grid) (c T P : PTm 1) (x : PTm n) : PTm n :=
  horizon (contDemand g c) (scalarAt T x) (scalarAt P x) (succ zero) x

/-- The slack of the grid of the continuation is that of `g`. -/
theorem node_slack_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    taylorSlack (constantCap c) (stageGrid (nodeGrid g s₀ c T P)) (capLength c) = contSlack g c := rfl

theorem node_slack_offset_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    slackOffset (stageGrid (nodeGrid g s₀ c T P)) (capLength c) x = slackOffset (stageGrid g) (capLength c) x := rfl

/-- **The anchor of the continuation is fixed**: its exponent is the program `fixedExp j s₀` of the
near order of `g` and of `s₀`, for every cap and every `T`, `P`. -/
theorem node_join_anchor_fixed (g : Grid) (s₀ : Inputs) (c T P c' T' P' : PTm 1) :
    nodeExp (nodeGrid g s₀ c T P) s₀ = fixedExp g.nearOrder s₀ ∧
      nodeExp (nodeGrid g s₀ c T P) s₀ = nodeExp (nodeGrid g s₀ c' T' P') s₀ :=
  ⟨rfl, rfl⟩

/-! ### The stage zero -/

/-- **`cap₀`**: the radius-32 cap of the stage-zero self germ at the demand `p = D(0, k, x)`, for
`ν = nodeNorm g s₀`, from the node-source inputs, the margin and the demand identity. -/
theorem node_block_cap₀ (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    (hk : Γ ⊢[PRAAx] ap3 (contDemand g c) zero k x ≐ firstDemand g c T P x) :
    Γ ⊢[PRAAx] diskCap
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero k x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero (ap3 (contDemand g c) zero k x) x)
        (pairT zero x)) (num 32) one (inst2 (constantCap c) zero x) one := by
  let W := windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)
  let p := ap3 (contDemand g c) zero k x
  let p₀ := firstDemand g c T P x
  have paid : Γ ⊢[PRAAx] decayGuard (nodeJoinStage g s₀ c T P) (inst3 W zero p₀ x) (pairT zero x) :=
    node_decay_guard_paid g s₀ c T P x
  have eW : Γ ⊢[PRAAx] inst3 W zero p₀ x ≐ inst3 W zero p x := congrInst3 W (.eqRefl zero) hk.eqSymm (.eqRefl x)
  have e := Prf.eqSubst (decayGuard (nodeJoinStage g s₀ c T P) (var 0) (var 1) : Fm PTm 2)
    ![inst3 W zero p₀ x, pairT zero x] ![inst3 W zero p x, pairT zero x]
    (fun i => by fin_cases i <;> first | exact (eW : Γ ⊢[PRAAx] _ ≐ _) | exact (Prf.eqRefl _ : Γ ⊢[PRAAx] _ ≐ _))
    (by simpa [subst_decayGuard] using paid)
  have guard : Γ ⊢[PRAAx] decayGuard (nodeJoinStage g s₀ c T P) (inst3 W zero p x) (pairT zero x) := by
    simpa [subst_decayGuard] using e
  exact node_block_cap_window g s₀ c T P _ x _ _ srcF clock hw hv margin guard hc1

/-- **The stage-zero germ inputs** of `nodeSelfGerm`, from `cap₀`, the stage-one length and overlap. -/
theorem node_zero_germ_inputs (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G' : PTm 3) (k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x))
    (hk : Γ ⊢[PRAAx] ap3 (contDemand g c) zero k x ≐ firstDemand g c T P x)
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) k x) ≐ succ (inst3 degreeProgram (succ zero) k x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) k x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero k x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero (ap3 (contDemand g c) zero k x) x)
        (pairT zero x)) (k+two)) :
    Γ ⊢[PRAAx] wideGermInputs (nodeSelfGerm g s₀ c T P G') (constantCap c) (contDemand g c) zero k x :=
  stage_zero_germ_inputs _ _ _ G' (constantCap c) (contDemand g c) k x
    (node_block_cap₀ g s₀ c T P k x srcF clock hv hw margin hc1 hk) hC₁ overlap

/-! ### The top theorem -/

/-- **The node-source continuation with a fixed anchor.** The anchored pole argument on the
normalised node-source quadrature (density of the source configured for each node at the fixed
order `j + 1`, kernel and arguments on the anchored kernel grid with the fixed anchor exponent
`fixedExp j s₀`, normalisation `nodeNorm g s₀`), with the stage-zero germ inputs discharged. -/
theorem node_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G' : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the germs: the stages `0 < t < T(x)`, the stage-one inputs, the stage `T(x)`
    (germsPos : Γ ⊢[PRAAx] onSchedule (scalarAt T x) (lt zero (var 0) ⟶
      wideGermInputs (nodeSelfGerm g s₀ c T P G') (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x)
        (Syn.shift x)))
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    (hC : Γ ⊢[PRAAx] length (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x)
      (num 4) one B one)
    -- (iv) the pole test (on the normalised node-source quadrature)
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P))
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx] φ := by
  have hsx := node_source_ready g s₀ c T P x srcF hv
  have hρ := node_density_window (nodeGrid g s₀ c T P) s₀ M _ x srcF srcG (node_grid_floor g s₀ c T P x) clock
    unitAtNodes scalar
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x
  have zero₀ := node_zero_germ_inputs g s₀ c T P G' (nodeStageOne g c T P x) x srcF clock hv hw margin hc1
    (first_demand_step g c T P x hT) hC₁ overlap
  have germs := schedule_from_zero _ (constantCap c) (contDemand g c) (scalarAt T x) (scalarAt P x) x zero₀ germsPos
  have both := schedule_nodes (nodeGrid g s₀ c T P) (nodeExp g s₀) c (scalarAt T x) (scalarAt P x) x hsx
    (node_clock_room g s₀ c T P x) (node_anchor_room g s₀ c T P x) hu hv hw (final_large g c (scalarAt P x) x final)
    (node_schedule_horizon g s₀ c T P x) (node_log_clock_paid g s₀ c T P x) (node_kernel_clock_paid g s₀ c T P x)
  have main := rho_anchored_pole_contradiction (Γ := Γ) (nodeNorm g s₀) (nodeDensityBody (nodeGrid g s₀ c T P) s₀)
    (nodeGrid g s₀ c T P) (nodeExp g s₀) phase c (nodeSelfGerm g s₀ c T P G') (scalarAt T x) (scalarAt P x) x B
    (scalarAt (joinBound g c T P) x) φ
  rw [node_slack_eq, node_slack_offset_eq] at main
  exact main hρ hF hsx germs (node_schedule_guards g s₀ c T P x hu)
    (.allI (.impI (.impI (both.allOpen.wk.wk.impE Prf.hyp1).andE₂)))
    (.allI (.impI (both.allOpen.wk.impE Prf.hyp0).andE₁))
    (node_anchor_room g s₀ c T P x) (node_clock_room g s₀ c T P x) room
    (stage_length _ _ _ G' (firstDemand g c T P x) x)
    (stage_initial _ _ _ G' (firstDemand g c T P x) x)
    hC hcan germ final hc witness

#print axioms node_join_anchor_fixed
#print axioms node_block_cap₀
#print axioms node_zero_germ_inputs
#print axioms node_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinTop
