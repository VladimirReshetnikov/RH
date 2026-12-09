import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainGrid

/-!
# The continuation step and the iteration for a split quadrature

Notation of `AnchoredChainGrid`: for two grids `gd` (the density grid) and `gk` (the kernel grid)
the split quadrature has the weights `w_i = ρ_i(gd) · (1/n_i(gd)) · κ_i(gk)`
(`splitWeightBody gd gk`) and the Taylor arguments `a_i` of `gk` (`argumentBody gk`). With `gd = gk`
it is the quadrature of one grid (`splitWeightBody g g = weightBody g` by `rfl`).

The pilot (`FinitePolePilotBox`, `FinitePolePilotIteration`, `FinitePolePilotTransfer`) is generic in
the weight and argument programs. The one-grid modules `ActualLaplaceStep`, `ActualLaplaceIteration`,
`ActualLaplacePole` and `WideCapAssembly` read the grid only in two places:

* positivity of the weights and arguments on a window, `positive_grid g` from `sourceReady g` and
  `nearRows g`; for the split weights it is `AnchoredChainGrid.split_positive_grid`, from
  `sourceReady gd`, `nearRows gd` and `1 ≤ v'(gk)` (the shift denominator of the kernel grid);
* the argument floor `ActualLaplaceFloor.argument_floor g` from `farNode g` and `sourceReady g`; the
  arguments are those of `gk`, so it is read on `gk`.

Neither use needs density and kernel from the same grid. Proved here, as object derivations for free
terms, with `w = splitWeightBody gd gk`, `a = argumentBody gk`:

* `split_witness_contradiction`: the copy of `ActualLaplaceStep.actual_witness_contradiction`;
* `splitStageBody`, `split_stage_body`: the copy of `ActualLaplaceIteration.actualStageBody` and
  `stage_body`; the stage body carries `sourceReady gd`, `sourceReady gk` and `nearRows gd`, and the
  far-node inequality `farNode gk`;
* `splitObservedInputs`, `split_observed_iteration`, `split_observed_pole_contradiction`: the copies of
  `WideCapAssembly.observedStageInputs`, `observed_continuation_iteration` and
  `observed_pole_contradiction`; at the stage `T` the hypotheses are `sourceReady gd`, `nearRows gd`
  and `1 ≤ v'(gk)`.

Not proved here: the displayed hypotheses of each theorem (the stage inputs under the observation,
the initial agreement, the germ and the pole test at the stage `T`); nothing beyond the hypotheses
of the one-grid statements, with the source guard of `gk` added where the floor or positivity reads
the kernel grid.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainStep

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon observation)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open GaussianPositiveRealArithmetic (positiveTerms)
open ActualLaplaceFloor (farNode argument_floor near_prefix)
open ActualLaplaceIteration (excess excess_at five_payment monus_payment)
open ActualLaplaceStep (stepClock stepTail)
open ActualScheduleOnSchedule (scheduleStep transfer_on_schedule)
open FinitePolePilotBox (phaseBody phaseBounds witness_contradiction)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (localInputs stageBody stageObservation obsCode obs_correct stage_step
  rows_window_congr)
open FinitePolePilotTransfer (chartOverlap coefficientRows coefficients_of_disk disk_of_coefficients)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open SignedGammaWindowSelection.Grid (scalarAt)
open AnchoredChainGrid (splitWeightBody split_positive_grid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Positivity and the contradiction -/

/-- Positivity of the split quadrature on the window `N` from the sources of both grids and the
near rows of the density grid. -/
theorem split_positive (gd gk : Grid) (N y : PTm n) (hs : Γ ⊢[PRAAx] sourceReady gd y)
    (hk : Γ ⊢[PRAAx] sourceReady gk y) (hn : Γ ⊢[PRAAx] nearRows gd N y) :
    Γ ⊢[PRAAx] positiveTerms (splitWeightBody gd gk) N y ⋏ positiveTerms (argumentBody gk) N y :=
  split_positive_grid gd gk N y hs hn hk.andE₂.andE₂.andE₁

/-- The finite contradiction on the split quadrature (`actual_witness_contradiction` for a pair of
grids). -/
theorem split_witness_contradiction (gd gk : Grid) (phase : PTm 2) (M K d x C B p : PTm n) (φ : Fm PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady gd x) (hn : Γ ⊢[PRAAx] nearRows gd (M+K) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x))
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer (splitWeightBody gd gk) (argumentBody gk) d (M+K) x) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x)
    (witness : Γ ⊢[PRAAx] lower (sum (phaseBody phase (splitWeightBody gd gk) (argumentBody gk)) M
      (pairT (succ d) x)) (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  let positive := split_positive_grid gd gk (M+K) x hs hn hv
  witness_contradiction phase _ _ M K d x C B p φ positive.andE₁ positive.andE₂ hC hcan germ initial
    hpay hc witness

/-! ### The inputs of one stage -/

/-- The inputs at the stage `t` for the demand `k` at the stage `t+1`, on the split quadrature. -/
def splitStageBody (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
  let p := ap3 D t k x
  let N := inst3 Nw t p x
  let M := inst3 Nw (succ t) k x
  let d := inst3 Dg t p x
  let C := inst3 G t p x
  let B := inst3 Bc t p x
  let d' := inst3 Dg (succ t) k x
  let C' := inst3 G (succ t) k x
  let y := pairT t x
  let y' := pairT (succ t) x
  sourceReady gd y ⋏ sourceReady gk y ⋏ nearRows gd N y ⋏
  (length C ≐ succ d) ⋏ canonicalCoefficients C d (succ d) ⋏ diskCap C (num 4) one B one ⋏
  (length C' ≐ succ d') ⋏ chartOverlap C' C (k+two) ⋏
  chartOverlap (buffer (splitWeightBody gd gk) (argumentBody gk) d' M y')
    (buffer (splitWeightBody gd gk) (argumentBody gk) d M y) (k+two) ⋏
  le M N ⋏ farNode gk M y (num 32*stepTail B (k+two)) ⋏ le (two*stepTail B (k+two)) (succ d) ⋏
  le (num 5*succ d) p ⋏ le (succ (stepClock B (k+two))+succ d) p

/-- The inputs of one stage on the split quadrature give the inputs of the pilot. -/
theorem split_stage_body (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n)
    (h : Γ ⊢[PRAAx] splitStageBody gd gk Nw Dg G Bc D t k x) :
    Γ ⊢[PRAAx] stageBody (splitWeightBody gd gk) (argumentBody gk) Nw Dg G Bc (excess Nw D) D t k x := by
  unfold splitStageBody at h
  ipra_rcases h as ⟨hs, hk, hnear, hC, hcan, hcap, hC', hOv1, hOv2, hMN, hfar, hdeg, h5, hclk⟩
  have window := eq_add_of_le hMN
  have positive := split_positive gd gk _ (pairT t x) hs hk
    (near_prefix gd _ _ (pairT t x) (le_of_eq_add (d := zero) (window.eqTrans (add_zero _).eqSymm)) hnear)
  have five := five_payment _ _ h5
  unfold stageBody; rw [excess_at]
  exact .andI window (.andI positive.andE₁ (.andI positive.andE₂ (.andI hC (.andI hcan (.andI hcap (.andI hC'
    (.andI hOv2 (.andI hOv1 (.andI five.andE₁ (.andI (argument_floor gk _ _ (pairT t x) _ hk hfar)
      (.andI hdeg (.andI five.andE₂ (monus_payment _ _ _ hclk).andE₂))))))))))))

/-! ### The iteration with the stage inputs under the observation of their stage -/

/-- At every stage `t < T`, with `k = horizon D T K (t+1) x`: the observation of the stage `t` at
the demand `D(t,k,x)` implies the split stage inputs of the stage `t`. -/
def splitObservedInputs (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    stageObservation (splitWeightBody gd gk) (argumentBody gk) Nw Dg G (var 0)
      (ap3 D (var 0) (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
      (Syn.shift x) ⟶
    splitStageBody gd gk Nw Dg G Bc D (var 0)
      (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- The iteration on the split quadrature from the stage inputs under the observation. -/
theorem split_observed_iteration (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] splitObservedInputs gd gk Nw Dg G Bc D T K x)
    (base : Γ ⊢[PRAAx] stageObservation (splitWeightBody gd gk) (argumentBody gk) Nw Dg G zero
      (horizon D T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation (splitWeightBody gd gk) (argumentBody gk) Nw Dg G T K x := by
  refine (obs_correct _ _ Nw Dg G T K x).iffMp
    (transfer_on_schedule _ D T K x ((obs_correct _ _ Nw Dg G _ _ _).iffMpr base) ?_)
  unfold scheduleStep
  ipra_enter_only [hlt, held]
  have obs := (obs_correct (splitWeightBody gd gk) (argumentBody gk) Nw Dg G (var 0) _ (Syn.shift x)).iffMp held
  exact (obs_correct _ _ Nw Dg G (succ (var 0)) _ (Syn.shift x)).iffMpr
    (stage_step _ _ Nw Dg G Bc (excess Nw D) D (var 0) _ (Syn.shift x)
      (split_stage_body gd gk Nw Dg G Bc D (var 0) _ (Syn.shift x) ((inputs.allOpen.wk.wk.impE hlt).impE obs)) obs)

/-- The finite pole argument on the split quadrature from the stage inputs under the observation of
their stage. -/
theorem split_observed_pole_contradiction (gd gk : Grid) (phase : PTm 2) (Nw Dg G Bc : PTm 3) (D : PR 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (inputs : Γ ⊢[PRAAx] splitObservedInputs gd gk Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (splitWeightBody gd gk) (argumentBody gk) (inst3 Dg zero (horizon D T P zero x) x)
        (inst3 Nw zero (horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon D T P zero x) x) (horizon D T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady gd (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows gd (inst3 Nw T P x) (pairT T x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator (pairT T x)))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 Dg T P x) (succ (inst3 Dg T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hpay : Γ ⊢[PRAAx] le (num 5*succ (inst3 Dg T P x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 Nw T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (splitWeightBody gd gk) (argumentBody gk)) (inst3 Nw T P x)
        (pairT (succ (inst3 Dg T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have pay := five_payment (succ (inst3 Dg T P x)) P hpay
  exact split_witness_contradiction gd gk phase (inst3 Nw T P x) zero (inst3 Dg T P x) (pairT T x) (inst3 G T P x) B
    (monus P (succ (inst3 Dg T P x))) φ hs
    (near_prefix gd (inst3 Nw T P x+zero) (inst3 Nw T P x) (pairT T x)
      (le_congr (add_zero _).eqSymm (.eqRefl _) (le_refl _)) hn)
    hv hC hcan germ
    (disk_of_coefficients (splitWeightBody gd gk) (argumentBody gk) (inst3 Nw T P x+zero) (inst3 Dg T P x)
      (pairT T x) (inst3 G T P x) P hC pay.andE₁
      (rows_window_congr _ _ (inst3 Dg T P x) (pairT T x) (inst3 G T P x) P (add_zero _).eqSymm
        (split_observed_iteration gd gk Nw Dg G Bc D T P x inputs
          (coefficients_of_disk _ _ _ _ _ _ _ hC₀ initial))))
    pay.andE₂ hc witness

#print axioms split_witness_contradiction
#print axioms split_stage_body
#print axioms split_observed_iteration
#print axioms split_observed_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitChainStep
