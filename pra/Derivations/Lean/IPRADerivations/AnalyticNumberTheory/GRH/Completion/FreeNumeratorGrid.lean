import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinPole

/-!
# The joined continuation on a grid with a free kernel numerator

`OneBlockJoin` builds the joined continuation on `saturatedGrid g T`, the grid `g` with the kernel
numerator `j₀ := T u w` (`u/v` the shift, `w` the kernel denominator, `T` the number of stages).
That choice discharges the non-saturation guard `kernelRoom` (`T u w ≤ j₀ · 2v`) for free
(`OneBlockJoin.join_saturation`), but it fixes the stage-zero kernel exponent `σ₀ = j₀/w = T u`.

Here the same construction is made on the grid `g` itself: its own kernel numerator `j` (a free
field, e.g. `numeratorGrid g j = g` with `kernelNumerator := j`) is kept, and the guard becomes an
explicit hypothesis. Every program of the construction except the kernel reads only the shift, the
cap, `T`, `P` and the configuration, so the definitions below are those of `OneBlockJoin` with
`saturatedGrid g T` replaced by `g`; on `g = saturatedGrid g' T` they are those of `OneBlockJoin`
(`free_join_eq`, by `rfl`).

* `numeratorGrid g j`: `g` with the kernel numerator `j`;
* `freeInputs`, `freeGrid`, `freeAnchor`, `freeAnchored`, `freeStage`, `freeWindowProgram`,
  `freeWeight`, `freeArgument`, `freeWindow`, `freeNormWeight`: the configuration with the raised log
  clock, the one-block grid, the anchor exponent, the anchored grid, the anchored stage family, its
  window program, the anchored weights and arguments, the one-block window and the normalised
  weights, for the base grid `g`;
* `free_kernel_numerator`, `free_kernel_denominator`: the stage `t` has
  `J_t = j · 2v ∸ t · u w` over `W = w · 2v`, i.e. `σ_t = j/w - t u/(2v)`;
* `free_norm_one_block_contradiction`: `NormalisedJoinPole.norm_one_block_contradiction` on
  `freeGrid g s₀ c T P`, with the non-saturation `room : T(x) u w ≤ j · 2v` (`kernelRoom g T(x) x`)
  as a hypothesis. The proof is that of `norm_one_block_contradiction` with `join_saturation`
  replaced by `room`: the saturation enters the joined chain only through this guard.

Not proved here (explicit hypotheses of `free_norm_one_block_contradiction`): those of
`norm_one_block_contradiction` on the free grid, i.e. (i) `srcF`, `srcG`, `unitAtNodes`, `scalar`;
(ii) `germs`, `hC₀`, `initial`, `hC`, `hcan`, `germ`; (iii) `nodes`, `logGuards`; (iv) `hc`,
`witness`; (v) `hu`, `hv`, `final`; and the non-saturation guard `room`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nearRows sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid kernel_numerator_at kernel_denominator_at)
open BlockCoverDensity (schedule_guards)
open BlockNodesGuard (demand_floor)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapAssembly (wideGermInputs)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (taylorSlack taylorRadius slackOffset nodePrecision)
open SlackScheduleStage (kernelRoom kernelUnsaturated)
open MomentCapsSchedule (capLength)
open KernelExpLog (logGuard windowLog)
open AnchoredChainGrid (anchorGrid anchoredStage anchoredWeightBody anchoredArgumentBody)
open ContinuationAssembly (saturatedGrid contSlack contDemand nextDemand firstDemand)
open OneBlockRows (one_block_inputs oneOrder)
open OneBlockChoice (oneWindow)
open OneBlockJoinClock (clockInputs clockGrid clockAnchor clock_room clock_anchor_room anchored_window_top
  first_window_top clock_grid_room)
open OneBlockJoinWindows (anchored_schedule_density anchored_final_density)
open OneBlockJoin (joinBound joinGrid)
open NormalisedJoinStep (scaledBody)
open NormalisedJoinPole (norm_anchored_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The grid -/

/-- **The grid with the kernel numerator `j`**: `σ₀ = j/w` is free. -/
def numeratorGrid (g : Grid) (j : PTm 1) : Grid := { g with kernelNumerator := j }

/-- The configuration with the raised log clock, for the base grid `g`. -/
abbrev freeInputs (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Inputs := clockInputs g s₀ (joinBound g c T P)

/-- **The one-block grid** of the base grid `g` (no saturation). -/
abbrev freeGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid := clockGrid g s₀ (joinBound g c T P)

/-- The anchor exponent `e M - 1`. -/
abbrev freeAnchor (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 1 := clockAnchor g s₀ (joinBound g c T P)

/-- The anchored grid. -/
abbrev freeAnchored (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  anchorGrid (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P)

/-- The anchored stage family. -/
abbrev freeStage (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  anchoredStage (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P)

/-- The window program of the anchored stage family. -/
abbrev freeWindowProgram (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 3 :=
  windowProgram (freeStage g s₀ c T P) (constantCap c)

/-- The weight body of the anchored quadrature. -/
abbrev freeWeight (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  anchoredWeightBody (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P)

/-- The argument body of the anchored quadrature. -/
abbrev freeArgument (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  anchoredArgumentBody (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P)

/-- The one-block window (the nodes of the determinant side). -/
abbrev freeWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  oneWindow g (freeInputs g s₀ c T P) (joinBound g c T P) x

/-- The normalised weights `w̃_i = w_i 2^(-ν(x))`. -/
abbrev freeNormWeight (ν : PTm 1) (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  scaledBody ν (freeWeight g s₀ c T P)

/-- On the saturated grid the free construction is that of `OneBlockJoin`. -/
theorem free_join_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    freeGrid (saturatedGrid g T) s₀ c T P = joinGrid g s₀ c T P := rfl

/-- The slack of the stage family of the free grid is `contSlack g c`. -/
theorem free_slack_eq (g : Grid) (s₀ : Inputs) (c T P : PTm 1) :
    taylorSlack (constantCap c) (stageGrid (freeGrid g s₀ c T P)) (capLength c) = contSlack g c := rfl

/-! ### The kernel exponents of the stages -/

/-- **The kernel numerator of the stage `t`**: `J_t = j · 2v ∸ t · u w`. -/
theorem free_kernel_numerator (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (freeStage g s₀ c T P).kernelNumerator (pairT t x) ≐
      monus (scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x))
        (t*(scalarAt g.shiftNumerator x*scalarAt g.kernelDenominator x)) :=
  kernel_numerator_at (anchorGrid (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P)) t x

/-- **The kernel denominator of every stage**: `W = w · 2v`. -/
theorem free_kernel_denominator (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (freeStage g s₀ c T P).kernelDenominator (pairT t x) ≐
      scalarAt g.kernelDenominator x*(two*scalarAt g.shiftDenominator x) :=
  kernel_denominator_at (anchorGrid (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P)) t x

/-- **The stage zero**: `J_0 = j · 2v`, i.e. `σ₀ = j/w`. -/
theorem free_initial_numerator (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (freeStage g s₀ c T P).kernelNumerator (pairT zero x) ≐
      scalarAt g.kernelNumerator x*(two*scalarAt g.shiftDenominator x) :=
  (free_kernel_numerator g s₀ c T P zero x).eqTrans ((congrMonus (.eqRefl _) (zero_mul _)).eqTrans (monus_zero _))

/-! ### The normalised anchored continuation on the free grid -/

/-- **The normalised anchored continuation on the free grid.**
`NormalisedJoinPole.norm_one_block_contradiction` with `saturatedGrid g T` replaced by `g` and the
non-saturation `T(x) u w ≤ j · 2v` an explicit hypothesis `room`. -/
theorem free_norm_one_block_contradiction (ν : PTm 1) (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (G : PTm 3) (x B : PTm n) (φ : Fm PTm n)
    -- (i) the determinant side
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (freeGrid g s₀ c T P) (le one M) (freeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (freeGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (freeInputs g s₀ c T P)) (lift (oneOrder g (joinBound g c T P))) M)
      (freeWindow g s₀ c T P x) x)
    -- (ii) the germs
    (germs : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (wideGermInputs G (constantCap c) (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x)))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (freeNormWeight ν g s₀ c T P) (freeArgument g s₀ c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (freeWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x)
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
      (kernelUnsaturated (freeGrid g s₀ c T P) (var 0) (Syn.shift x) ⟶
        windowLog (freeAnchored g s₀ c T P)
          (inst3 (freeWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
          (var 0)
          (inst3 degreeProgram (var 0) (ap3 (contDemand g c) (var 0) (nextDemand g c T P x) (Syn.shift x))
            (Syn.shift x))
          (succ (nodePrecision (capLength c) (nextDemand g c T P x)
            (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
          (Syn.shift x)))
    (logGuards : Γ ⊢[PRAAx] onSchedule (scalarAt T x)
      (logGuard (freeAnchored g s₀ c T P)
        (inst3 (freeWindowProgram g s₀ c T P) (succ (var 0)) (nextDemand g c T P x) (Syn.shift x))
        (taylorRadius (constantCap c) (freeStage g s₀ c T P) (var 0) (nextDemand g c T P x) (Syn.shift x))
        (succ (nodePrecision (capLength c) (nextDemand g c T P x)
          (inst3 degreeProgram (succ (var 0)) (nextDemand g c T P x) (Syn.shift x)) (Syn.shift x)))
        (Syn.shift x)))
    -- (iv) the pole test
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (freeWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (freeNormWeight ν g s₀ c T P) (freeArgument g s₀ c T P))
        (inst3 (freeWindowProgram g s₀ c T P) (scalarAt T x) (scalarAt P x) x)
        (pairT (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x)))
      (succ (two*(B+one))) one)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    -- the non-saturation, now a hypothesis
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x) :
    Γ ⊢[PRAAx] φ := by
  have inputs := one_block_inputs g (freeInputs g s₀ c T P) (joinBound g c T P) M x
    srcF srcG unitAtNodes scalar hv
  have ready : Γ ⊢[PRAAx] sourceReady (freeGrid g s₀ c T P) x := inputs.andE₁
  have rowsW : Γ ⊢[PRAAx] nearRows (freeGrid g s₀ c T P) (freeWindow g s₀ c T P x) x := inputs.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le (BlockCoverFloor.scheduleFloor (constantCap c) (contSlack g c) (scalarAt T x)
      (scalarAt P x) zero x) (scalarAt (joinBound g c T P) x) := demand_floor _ _ T P x
  have rowsA : Γ ⊢[PRAAx] nearRows (freeGrid g s₀ c T P)
      (ActualScheduleWindow.windowAt (freeStage g s₀ c T P) (scalarAt (joinBound g c T P) x) x) x :=
    ActualLaplaceFloor.near_prefix _ _ _ x
      (anchored_window_top g s₀ (joinBound g c T P) _ x (le_refl _)) rowsW
  have density := anchored_schedule_density (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P) (constantCap c)
    (contSlack g c) (scalarAt T x) (scalarAt P x) x _ ready rowsA hF
  have last := anchored_final_density (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P) (constantCap c)
    (contSlack g c) (scalarAt T x) (scalarAt P x) x _ ready rowsA hF
  have rowsL : Γ ⊢[PRAAx] nearRows (freeGrid g s₀ c T P)
      (BlockCoverDensity.largestWindow (freeGrid g s₀ c T P) (constantCap c) (contSlack g c) (scalarAt T x)
        (scalarAt P x) x) x :=
    ActualLaplaceFloor.near_prefix _ _ _ x (first_window_top g s₀ (joinBound g c T P) _ x hF) rowsW
  have guards := schedule_guards (freeGrid g s₀ c T P) (constantCap c) (contSlack g c) (scalarAt T x)
    (scalarAt P x) x ready rowsL (clock_grid_room g s₀ (joinBound g c T P) _ x hu hF)
  have main := norm_anchored_pole_contradiction (Γ := Γ) ν (freeGrid g s₀ c T P) (freeAnchor g s₀ c T P) phase c G
    (scalarAt T x) (scalarAt P x) x B φ
  rw [free_slack_eq] at main
  exact main density germs guards nodes logGuards
    (clock_anchor_room g s₀ (joinBound g c T P) x)
    (clock_room g s₀ (joinBound g c T P) x)
    room hC₀ initial last.andE₁ last.andE₂ hC hcan germ final hc witness

#print axioms free_kernel_numerator
#print axioms free_initial_numerator
#print axioms free_norm_one_block_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FreeNumeratorGrid
