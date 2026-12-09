import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FreeNumeratorDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockNodesHorizon

/-!
# The kernel grid of the node-source continuation, anchored at a fixed exponent

Notation of `NodeSourceWindow`: for a base grid `g` (dyadic clock `v`, `b = 2^v`, near order `j`,
shift `u/v'`, kernel numerator `j_k` and denominator `w`, kernel clock `q`) and a configuration `s₀`,
`L = blockFloor g s₀` is the cutoff floor of the cofinal near bound at the fixed order `j + 1`, the
anchor cutoff is `n₀ = L + 2` (`fixedAnchor`), and `fixedGrid g s₀` has the offset `b (n₀ ∸ 2) = b L`,
so its nodes `b + o + i = b (L + 1) + i` have the cutoffs `n₀, n₀ + 1, …`.

## The anchor

The anchor exponent is `r = ⌈log₂(L + 1)⌉ ∸ 1` (`fixedExp j s₀ = pred (binaryLength (L + 1))`):
`2^r ≤ L + 1 ≤ 2 · 2^r` (`dyadic_anchor`), i.e. `2^r b ≤ b + o ≤ 2 · 2^r b`, the anchor guard
`anchorRoom` (`node_anchor_room`). It reads the near order `j` of `g` and the configuration `s₀`
only (`anchor_fixed`, by `rfl`): no demand, no cap, no `T`, no `P`.

## The grid

`nodeGrid g s₀ c T P` is `fixedGrid g s₀` (offset `b L`) with
* the kernel clock `q + freeKernelRaise g c T P + nodeDecayRaise g s₀ c T P` (the window kernel clock
  of `WindowGuardsPole`, and the decay cost sum of the stage-zero window, as in `FreeNumeratorDecay`);
* the log clock `p = v + r + freeLogRaise g c T P` (the window log clock of `WindowGuardsPole`);
* the source of `g` with the modulus `q(s₀)`, the mesh `mesh p` and the harmonic horizon
  `H = mesh(p) (4 · 2^(D_F) + 1) + 2 · 2^(D_F) b m` (`D_F` the doublings of the demand bound
  `F = joinBound g c T P`, `m = 4 · 2^(p ∸ v)`).
None of the programs read by the node-source density (offset, dyadic clock, near order, barrier
clock) is raised: the density is that of `fixedGrid g s₀`, independent of the demand
(`node_grid_density`). The kernel, the arguments, the windows and the demands read the shift, the
kernel numerator and denominator, the clocks, the anchor and the horizon.

## Results (arbitrary terms, arbitrary context)

* `dyadic_anchor`, `node_exp_at`, `anchor_fixed`, `node_grid_density`, `node_grid_floor`;
* `node_anchor_room`, `node_clock_room`, `node_source_ready` (from `srcF` and `1 ≤ v'`);
* `node_log_clock_paid`, `node_kernel_clock_paid`: the two clock bounds of
  `OneBlockNodesStage.schedule_nodes`;
* `node_grid_room`, `node_schedule_guards`: the horizon guard of the windows and `gridGuards` on the
  schedule (from `1 ≤ u`);
* `node_horizon_room`, `node_schedule_horizon`: the horizon inequality of the log guard on the
  schedule;
The decay guard paid by the kernel clock is proved in `NodeJoinMass`.

Not proved here: nothing beyond the displayed hypotheses (`srcF`, `1 ≤ v'`, `1 ≤ u`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus (le_fact)
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal subst_binaryLength)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum meshScale sourceReady integerCutoff)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (demand tail)
open ActualScheduleWindow (windowAt windowProgram gridGuards)
open ActualScheduleFamily (stageGrid baseDoublings)
open BlockCoverFloor (scheduleFloor subst_scheduleFloor gridRoom subst_gridRoom stage_guards base_doublings_mono)
open BlockNodesGuard (blockFloor demand_floor)
open ChartRecentringGuard (constantCap)
open ContinuationAssembly (contSlack firstDemand)
open AnchoredChainGrid (anchorGrid anchor_clock_at anchorRoom clockRoom anchoredStage)
open DecayCapWindow (decayCost decayRoom decayGuard)
open OneBlockJoin (joinBound)
open OneBlockJoinWindows (anchored_window_le)
open OneBlockNodesStage (horizonRoom stageM)
open OneBlockNodesHorizon (anchored_horizon_of)
open WindowGuardsPole (windowLogClock windowKernelClock windowBound)
open FreeNumeratorTop (freeLogRaise freeKernelRaise free_log_raise_at free_kernel_raise_at)
open NodeSourceWindow (fixedAnchor fixedGrid fixed_anchor_at fixed_offset_at fixed_floor)
open NodeJoinCap (nodeDensityBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The anchor exponent -/

/-- **The anchor exponent** `r = pred (binaryLength (L + 1))`, `L` the cutoff floor of the cofinal
near bound of `s₀` at the order `j + 1`: a program of the near order `j` and of `s₀` only. -/
def fixedExp (j : PTm 1) (s₀ : Inputs) : PTm 1 := pred (binaryLength (succ (cutoffWithPlaces s₀ (succ j))))

/-- The anchor exponent of the grid `g`. -/
abbrev nodeExp (g : Grid) (s₀ : Inputs) : PTm 1 := fixedExp g.nearOrder s₀

theorem node_exp_at (g : Grid) (s₀ : Inputs) (x : PTm n) :
    scalarAt (nodeExp g s₀) x = pred (binaryLength (succ (scalarAt (blockFloor g s₀) x))) := by
  simp [nodeExp, fixedExp, blockFloor, NearRowsBlockGrid.blockOrder, scalarAt, subst_binaryLength]

/-- `2^(⌈log₂ m⌉ ∸ 1) ≤ m ≤ 2 · 2^(⌈log₂ m⌉ ∸ 1)` for `m ≥ 1`. -/
theorem dyadic_anchor (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (pw two (pred (binaryLength m))) m ⋏ le m (two*pw two (pred (binaryLength m))) := by
  have hc := binary_length_correct (Γ := Γ) m
  refine .orE (zero_or_succ (binaryLength m)) ?_ ?_
  · have h : ((binaryLength m ≐ zero) :: Γ) ⊢[PRAAx] binaryLength m ≐ zero := Prf.hyp0
    have e0 : ((binaryLength m ≐ zero) :: Γ) ⊢[PRAAx] pw two (pred (binaryLength m)) ≐ one :=
      (congrAp2 powF ((congrPred h).eqTrans pred_zero) (.eqRefl two)).eqTrans (pw_zero two)
    have e1 : ((binaryLength m ≐ zero) :: Γ) ⊢[PRAAx] pw two (binaryLength m) ≐ one :=
      (congrAp2 powF h (.eqRefl two)).eqTrans (pw_zero two)
    have up : ((binaryLength m ≐ zero) :: Γ) ⊢[PRAAx] le m one := le_congr (.eqRefl _) e1 hc.andE₁.wk
    have two1 : ((binaryLength m ≐ zero) :: Γ) ⊢[PRAAx] le one (two*one) := by ipra_le 1
    exact .andI (le_congr e0.eqSymm (.eqRefl _) hm.wk)
      (le_congr (.eqRefl _) (congrMul (.eqRefl two) e0.eqSymm) (le_trans up two1))
  · have h : ((binaryLength m ≐ succ (pred (binaryLength m))) :: Γ) ⊢[PRAAx]
        binaryLength m ≐ succ (pred (binaryLength m)) := Prf.hyp0
    have e1 : ((binaryLength m ≐ succ (pred (binaryLength m))) :: Γ) ⊢[PRAAx]
        pw two (binaryLength m) ≐ two*pw two (pred (binaryLength m)) :=
      (congrAp2 powF h (.eqRefl two)).eqTrans ((pw_succ two _).eqTrans (mul_comm _ _))
    have up := le_congr (.eqRefl _) e1 hc.andE₁.wk
    have hq : ((binaryLength m ≐ succ (pred (binaryLength m))) :: Γ) ⊢[PRAAx]
        lt (pred (binaryLength m)) (binaryLength m) :=
      lt_congr (.eqRefl _) h.eqSymm (le_refl (succ (pred (binaryLength m))))
    have minimal := binary_length_minimal m _ hq
    have low : ((binaryLength m ≐ succ (pred (binaryLength m))) :: Γ) ⊢[PRAAx]
        le (pw two (pred (binaryLength m))) m := by
      refine .orE (lt_or_le (pw two (pred (binaryLength m))) m) (le_of_lt Prf.hyp0) ?_
      exact .botE _ (minimal.wk.impE Prf.hyp0)
    exact .andI low up

/-! ### The grid -/

/-- The log clock program `p = v + r + freeLogRaise`. -/
def nodeLogClock (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 :=
  g.gridClock+nodeExp g s₀+freeLogRaise g c T P

/-- The harmonic horizon `H = mesh(p) (4 · 2^(D_F) + 1) + 2 · 2^(D_F) b m`. -/
def nodeHorizonAt (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  GammaEulerConstantName.mesh (scalarAt (nodeLogClock g s₀ c T P) x)*
      succ (num 4*pw two (baseDoublings g (scalarAt (joinBound g c T P) x) x))+
    two*(pw two (baseDoublings g (scalarAt (joinBound g c T P) x) x)*
      (nodeDen g x*meshFactor (scalarAt (nodeLogClock g s₀ c T P) x) (scalarAt g.gridClock x)))
ipra_subst nodeHorizonAt [subst_scalarAt, GammaEulerConstantName.subst_mesh, baseDoublings, nodeDen, meshFactor]

/-- The anchored stage family of the fixed grid (the stage zero read by the decay payment). -/
abbrev nodePayStage (g : Grid) (s₀ : Inputs) : Grid := anchoredStage (fixedGrid g s₀) (nodeExp g s₀)

/-- The window of the stage zero at the first demand. -/
def nodePayWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  inst3 (windowProgram (nodePayStage g s₀) (constantCap c)) zero (firstDemand g c T P x) x
ipra_subst nodePayWindow [subst_scalarAt]

/-- The decay cost of the node `var 0` of the stage zero at the datum `var 1`. -/
def nodeDecayBody (g : Grid) (s₀ : Inputs) : PTm 2 := decayCost (nodePayStage g s₀) (var 0) (pairT zero (var 1))

/-- The decay cost sum of the stage-zero window. -/
def nodeDecaySum (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  ap2 (sumF (nodeDecayBody g s₀)) (nodePayWindow g s₀ c T P x) x

/-- The decay cost sum as a program of the datum. -/
def nodeDecayRaise (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 := nodeDecaySum g s₀ c T P (var 0)

/-- **The kernel grid of the node-source continuation.** -/
def nodeGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  { fixedGrid g s₀ with
    kernelClock := g.kernelClock+freeKernelRaise g c T P+nodeDecayRaise g s₀ c T P
    logClock := nodeLogClock g s₀ c T P
    source := { g.source with
      modulus := s₀.leftModulus
      mesh := GammaEulerConstantName.mesh (nodeLogClock g s₀ c T P)
      horizon := nodeHorizonAt g s₀ c T P (var 0) } }

/-- **The anchor is fixed**: the anchor exponent of the grid of the continuation is a program of the
near order `j` of `g` and of `s₀` only; it does not read `c`, `T`, `P`. -/
theorem anchor_fixed (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    nodeExp (nodeGrid g s₀ c T P) s₀ = fixedExp g.nearOrder s₀ := rfl

/-- The anchor cutoff `n₀ = L + 2` of the grid of the continuation does not read the demand. -/
theorem anchor_cutoff_fixed (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    fixedAnchor (nodeGrid g s₀ c T P) s₀ = fixedAnchor g s₀ := rfl

/-- **The node-source density of the grid of the continuation does not read the demand**: it is
the node-source density of the fixed grid. -/
theorem node_grid_density (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    nodeDensityBody (nodeGrid g s₀ c T P) s₀ = nodeDensityBody (fixedGrid g s₀) s₀ := rfl

/-- The anchor floor `L ≤ k_0` of the grid of the continuation. -/
theorem node_grid_floor (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (scalarAt (blockFloor (nodeGrid g s₀ c T P) s₀) x) (integerCutoff (nodeGrid g s₀ c T P) zero x) :=
  fixed_floor g s₀ x

theorem node_log_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (nodeLogClock g s₀ c T P) x =
      scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x+windowLogClock g c (scalarAt T x) (scalarAt P x) x := by
  rw [← free_log_raise_at g c T P x]
  simp only [nodeLogClock, scalarAt, PTm.subst_add]

theorem node_horizon_at (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    scalarAt (nodeHorizonAt g s₀ c T P (var 0)) x = nodeHorizonAt g s₀ c T P x := by
  show Syn.subst (fun _ => x) (nodeHorizonAt g s₀ c T P (var 0)) = _
  simp only [subst_nodeHorizonAt, Syn.subst_var]

/-! ### The guards of the anchor -/

/-- **The anchor guard** `2^r b ≤ b + o ≤ 2 · 2^r b`. -/
theorem node_anchor_room (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] anchorRoom (nodeGrid g s₀ c T P) (nodeExp g s₀) x := by
  have da := dyadic_anchor (Γ := Γ) (succ (scalarAt (blockFloor g s₀) x)) (Common.one_le_succ _)
  rw [← node_exp_at g s₀ x] at da
  have em : Γ ⊢[PRAAx] monus (succ (succ (scalarAt (blockFloor g s₀) x))) two ≐ scalarAt (blockFloor g s₀) x :=
    (congrMonus (by ipra_ring : Γ ⊢[PRAAx] succ (succ (scalarAt (blockFloor g s₀) x)) ≐
      scalarAt (blockFloor g s₀) x+two) (.eqRefl two)).eqTrans (add_monus _ _)
  have eo : Γ ⊢[PRAAx] scalarAt (nodeGrid g s₀ c T P).offset x+pw two (scalarAt g.gridClock x) ≐
      pw two (scalarAt g.gridClock x)*succ (scalarAt (blockFloor g s₀) x) := by
    show Γ ⊢[PRAAx] scalarAt (fixedGrid g s₀).offset x+pw two (scalarAt g.gridClock x) ≐ _
    rw [fixed_offset_at, fixed_anchor_at]
    exact (congrAdd (congrMul (.eqRefl _) em) (.eqRefl _)).eqTrans (by ipra_ring)
  have ep : Γ ⊢[PRAAx] pw two (scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x) ≐
      pw two (scalarAt g.gridClock x)*pw two (scalarAt (nodeExp g s₀) x) := pw_add two _ _
  unfold anchorRoom
  show Γ ⊢[PRAAx] le (pw two (scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x))
      (scalarAt (nodeGrid g s₀ c T P).offset x+pw two (scalarAt g.gridClock x)) ⋏
    le (scalarAt (nodeGrid g s₀ c T P).offset x+pw two (scalarAt g.gridClock x))
      (two*pw two (scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x))
  refine .andI (le_congr ep.eqSymm eo.eqSymm (mul_le_mul_left _ da.andE₁)) ?_
  exact le_congr eo.eqSymm
    ((by ipra_ring : Γ ⊢[PRAAx] pw two (scalarAt g.gridClock x)*(two*pw two (scalarAt (nodeExp g s₀) x)) ≐
      two*(pw two (scalarAt g.gridClock x)*pw two (scalarAt (nodeExp g s₀) x))).eqTrans
      (congrMul (.eqRefl two) ep.eqSymm))
    (mul_le_mul_left _ da.andE₂)

/-- **The clock guard** `v + r ≤ p`. -/
theorem node_clock_room (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] clockRoom (nodeGrid g s₀ c T P) (nodeExp g s₀) x := by
  unfold clockRoom
  show Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x) (scalarAt (nodeLogClock g s₀ c T P) x)
  rw [node_log_at]
  exact le_add_right _ _

/-- **The source of the grid is ready** from `srcF` and `1 ≤ v'`. -/
theorem node_source_ready (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] sourceReady (nodeGrid g s₀ c T P) x := by
  have clock := node_clock_room (Γ := Γ) g s₀ c T P x
  unfold clockRoom at clock
  have mesh : Γ ⊢[PRAAx] scalarAt (GammaEulerConstantName.mesh (nodeLogClock g s₀ c T P)) x ≐
      GammaEulerConstantName.mesh (scalarAt (nodeLogClock g s₀ c T P) x) := by
    simp only [scalarAt, GammaEulerConstantName.subst_mesh]; exact .eqRefl _
  exact .andI (le_trans (le_add_right _ _) clock) (.andI srcF.andE₁ (.andI hv mesh))

/-! ### The clocks of the node comparison -/

/-- **The log clock pays the window programs** on the anchored grid. -/
theorem node_log_clock_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (windowLogClock (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) c (scalarAt T x) (scalarAt P x) x)
      (monus (scalarAt (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)).logClock x)
        (scalarAt (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)).gridClock x)) := by
  rw [anchor_clock_at]
  show Γ ⊢[PRAAx] le (windowLogClock g c (scalarAt T x) (scalarAt P x) x)
    (monus (scalarAt (nodeLogClock g s₀ c T P) x) (scalarAt g.gridClock x+scalarAt (nodeExp g s₀) x))
  rw [node_log_at]
  exact le_congr (.eqRefl _) (add_monus' _ _).eqSymm (le_refl _)

/-- **The kernel clock pays the window programs** on the anchored grid. -/
theorem node_kernel_clock_paid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (windowKernelClock (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) c (scalarAt T x) (scalarAt P x)
        (windowBound (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) x) x)
      (scalarAt (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)).kernelClock x) := by
  have hk : scalarAt (g.kernelClock+freeKernelRaise g c T P+nodeDecayRaise g s₀ c T P) x =
      scalarAt g.kernelClock x+windowKernelClock g c (scalarAt T x) (scalarAt P x) (windowBound g x) x+
        scalarAt (nodeDecayRaise g s₀ c T P) x := by
    rw [← free_kernel_raise_at g c T P x]
    simp only [scalarAt, PTm.subst_add]
  show Γ ⊢[PRAAx] le (windowKernelClock g c (scalarAt T x) (scalarAt P x) (windowBound g x) x)
    (scalarAt (g.kernelClock+freeKernelRaise g c T P+nodeDecayRaise g s₀ c T P) x)
  rw [hk]
  exact le_trans (le_add_left _ _) (le_add_right _ _)

/-! ### The horizon -/

/-- **The horizon guard of the windows**: `gridRoom` at the floor of the stage zero, from `1 ≤ u`. -/
theorem node_grid_room (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] gridRoom (nodeGrid g s₀ c T P)
      (scheduleFloor (constantCap c) (contSlack g c) (scalarAt T x) (scalarAt P x) zero x) x := by
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x
  have hd : Γ ⊢[PRAAx] le (pw two (baseDoublings g (scheduleFloor (constantCap c) (contSlack g c) (scalarAt T x)
      (scalarAt P x) zero x) x)) (pw two (baseDoublings g (scalarAt (joinBound g c T P) x) x)) :=
    pw_le_pw_exp Common.one_le_two (base_doublings_mono g _ _ x hF)
  have big := mul_le_mul_left two (mul_le_mul_right
    (nodeDen g x*meshFactor (scalarAt (nodeLogClock g s₀ c T P) x) (scalarAt g.gridClock x)) hd)
  have hH : Γ ⊢[PRAAx] le (two*(pw two (baseDoublings g (scalarAt (joinBound g c T P) x) x)*
      (nodeDen g x*meshFactor (scalarAt (nodeLogClock g s₀ c T P) x) (scalarAt g.gridClock x))))
      (nodeHorizonAt g s₀ c T P x) := le_add_left _ _
  have hH' : Γ ⊢[PRAAx] le (nodeHorizonAt g s₀ c T P x) (fact (scalarAt (nodeGrid g s₀ c T P).source.horizon x)) := by
    show Γ ⊢[PRAAx] le _ (fact (scalarAt (nodeHorizonAt g s₀ c T P (var 0)) x))
    rw [node_horizon_at]
    exact le_fact _
  exact .andI hu (le_trans big (le_trans hH hH'))

/-- **The grid guards on the schedule**, from `1 ≤ u`. -/
theorem node_schedule_guards (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x)) :
    Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (gridGuards (stageGrid (nodeGrid g s₀ c T P))
        (num 32*tail (constantCap c) (var 0)
          (horizon (demand (constantCap c) (contSlack g c)) (Syn.shift (scalarAt T x)) (Syn.shift (scalarAt P x))
            (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (var 0) (Syn.shift x)) := by
  have room := node_grid_room g s₀ c T P x hu
  have room' : (lt (var 0) (Syn.shift (scalarAt T x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      gridRoom (nodeGrid g s₀ c T P) (scheduleFloor (constantCap c) (contSlack g c) (Syn.shift (scalarAt T x))
        (Syn.shift (scalarAt P x)) zero (Syn.shift x)) (Syn.shift x) := by
    simpa only [Fm.shift, subst_gridRoom, subst_scheduleFloor, PTm.subst_zero, Syn.shift] using room.shift.wk
  exact .allI (.impI (stage_guards (nodeGrid g s₀ c T P) (constantCap c) (contSlack g c) _ _ (var 0) (Syn.shift x)
    Prf.hyp0 room'))

/-- **The horizon inequality of the log guard** at every window of a stage `t ≤ T` of the schedule. -/
theorem node_horizon_room (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (Tn Pn t x : PTm n)
    (ht : Γ ⊢[PRAAx] le t Tn)
    (hF : Γ ⊢[PRAAx] le (scheduleFloor (constantCap c) (contSlack g c) Tn Pn zero x) (scalarAt (joinBound g c T P) x)) :
    Γ ⊢[PRAAx] horizonRoom (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀))
      (inst3 (windowProgram (anchoredStage (nodeGrid g s₀ c T P) (nodeExp g s₀)) (constantCap c)) t
        (horizon (demand (constantCap c) (contSlack g c)) Tn Pn t x) x) x := by
  have hN := anchored_window_le (nodeGrid g s₀ c T P) (nodeExp g s₀) (constantCap c) (contSlack g c) Tn Pn t x
    (scalarAt (joinBound g c T P) x) ht hF
  have hH : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt (nodeGrid g s₀ c T P).logClock x)*
      succ (num 4*pw two (baseDoublings g (scalarAt (joinBound g c T P) x) x)))
      (scalarAt (nodeGrid g s₀ c T P).source.horizon x) := by
    show Γ ⊢[PRAAx] le _ (scalarAt (nodeHorizonAt g s₀ c T P (var 0)) x)
    rw [node_horizon_at]
    exact le_add_right _ _
  exact anchored_horizon_of (nodeGrid g s₀ c T P) (nodeExp g s₀) (scalarAt (joinBound g c T P) x) _ x _
    (node_clock_room g s₀ c T P x) (node_anchor_room g s₀ c T P x) hN hH (le_succ_self _)

/-- **The horizon inequality on the schedule** (the hypothesis `hH` of `schedule_nodes`). -/
theorem node_schedule_horizon (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (horizonRoom (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀))
        (stageM (anchorGrid (nodeGrid g s₀ c T P) (nodeExp g s₀)) c (Syn.shift (scalarAt T x))
          (Syn.shift (scalarAt P x)) (var 0) (Syn.shift x))
        (Syn.shift x)) := by
  have hF := demand_floor (Γ := Γ) (constantCap c) (contSlack g c) T P x
  have hF' : (lt (var 0) (Syn.shift (scalarAt T x)) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (scheduleFloor (constantCap c) (contSlack g c) (Syn.shift (scalarAt T x)) (Syn.shift (scalarAt P x)) zero
        (Syn.shift x)) (scalarAt (joinBound g c T P) (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scheduleFloor, subst_scalarAt, PTm.subst_zero, Syn.shift] using hF.shift.wk
  exact .allI (.impI (node_horizon_room g s₀ c T P _ _ (succ (var 0)) (Syn.shift x) Prf.hyp0 hF'))

#print axioms dyadic_anchor
#print axioms node_anchor_room
#print axioms node_clock_room
#print axioms node_source_ready
#print axioms node_log_clock_paid
#print axioms node_kernel_clock_paid
#print axioms node_grid_room
#print axioms node_schedule_guards
#print axioms node_horizon_room
#print axioms node_schedule_horizon

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinGrid
