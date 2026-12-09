import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NormalisedJoinStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceWindow

/-!
# The continuation chain for a weight read through positivity only, and the node-source weights

Notation of `SplitChainStep`, `NormalisedJoinStep`: the pilot (`FinitePolePilotIteration`,
`FinitePolePilotBox`) is generic in the weight program `f` and the argument program; the split and
normalised chains are stated for the weight `splitWeightBody gd gk` (or its normalisation) and read
the density grid `gd` only to derive positivity of the weights (`split_positive`, `norm_positive`).
The node-source weights `NodeSourceWindow.nodeWeights gd gk s₀` are not of that form (the density
at node `i` reads the source configured for `k_i`), so those chains do not apply as they stand. This
module restates the chain with positivity itself as the stage input:

* `positive_terms_prefix`: positivity on a window gives positivity on every shorter window;
* `posStageBody`, `pos_stage_body`: the inputs of one stage for an arbitrary weight program `f` and
  the arguments of a kernel grid `gk`: the positivity of `f` and of the arguments on the window `N`
  of the stage, `sourceReady gk` (read only by the argument floor), and the inputs of
  `NormalisedJoinStep.normStageBody` that do not read the density; they give the pilot's `stageBody`;
* `posObservedInputs`, `pos_observed_iteration`, `pos_observed_pole_contradiction`: the iteration
  and the finite pole argument, with the positivity of `f` and of the arguments at the stage `T`;
* `nodeNormWeight ν gd gk s₀ = scaledBody ν (nodeWeights gd gk s₀)`: the normalised node-source
  weights; `node_norm_positive`: their positivity (and that of the arguments of `gk`) on every
  window, at any datum `y` (in particular at a stage `y = (t, x)`), from the node-source inputs of
  `NodeSourceWindow.node_positive_window` at `y`;
* `node_observed_pole_contradiction`: the finite pole argument for the normalised node-source
  weights, with the positivity at the stage `T` discharged by `node_positive_window` at `(T, x)`.

The positivity at the stages `t < T` stays inside `posObservedInputs` (as `nearRows` stays inside
`normObservedInputs`); at each stage it is discharged by `node_norm_positive` at `(t, x)`.

Not proved here: the displayed hypotheses of each theorem; nothing else is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceChain

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon observation)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPositiveRealArithmetic (positiveTerms positive_term subst_positiveTerms)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open ActualLaplaceFloor (farNode argument_floor)
open ActualLaplaceIteration (excess excess_at five_payment monus_payment)
open ActualLaplaceStep (stepClock stepTail)
open ActualScheduleOnSchedule (scheduleStep transfer_on_schedule)
open FinitePolePilotBox (phaseBody phaseBounds witness_contradiction)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open FinitePolePilotIteration (stageBody stageObservation obsCode obs_correct stage_step rows_window_congr)
open FinitePolePilotTransfer (chartOverlap coefficients_of_disk disk_of_coefficients)
open PrimeRemainderCenterName (source)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody integerCutoff sourceReady)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open NormalisedJoinStep (scaledBody scaled_positive_terms)
open NearRowsCofinal (guardRows scalarAtCutoff)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open BlockNodesGuard (blockFloor)
open NodeSourceWindow (nodeWeights node_positive_window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Positivity on a shorter window -/

/-- Positivity on the window `N` gives positivity on every window `N' ≤ N`. -/
theorem positive_terms_prefix (f : PTm 2) (N N' y : PTm n) (h : Γ ⊢[PRAAx] le N' N)
    (p : Γ ⊢[PRAAx] positiveTerms f N y) : Γ ⊢[PRAAx] positiveTerms f N' y := by
  refine .allI (.impI ?_)
  have hi : (lt (var 0) (Syn.shift N') :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N') := Prf.hyp0
  have hS : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift N') (Syn.shift N) := by
    simpa only [Fm.shift, Syn.shift, subst_le] using h.shift
  have pS : Γ.map Fm.shift ⊢[PRAAx] positiveTerms f (Syn.shift N) (Syn.shift y) := by
    simpa only [Fm.shift, subst_positiveTerms, Syn.shift] using p.shift
  exact positive_term f _ _ (var 0) pS.wk (lt_of_lt_of_le hi hS.wk)

/-! ### The inputs of one stage -/

/-- The inputs at the stage `t` for the demand `k` at the stage `t+1`, for the weight program `f` and
the arguments of `gk`: positivity on the window of the stage instead of the density grid. -/
def posStageBody (f : PTm 2) (gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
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
  positiveTerms f N y ⋏ positiveTerms (argumentBody gk) N y ⋏ sourceReady gk y ⋏
  (length C ≐ succ d) ⋏ canonicalCoefficients C d (succ d) ⋏ diskCap C (num 4) one B one ⋏
  (length C' ≐ succ d') ⋏ chartOverlap C' C (k+two) ⋏
  chartOverlap (buffer f (argumentBody gk) d' M y') (buffer f (argumentBody gk) d M y) (k+two) ⋏
  le M N ⋏ farNode gk M y (num 32*stepTail B (k+two)) ⋏ le (two*stepTail B (k+two)) (succ d) ⋏
  le (num 5*succ d) p ⋏ le (succ (stepClock B (k+two))+succ d) p

/-- The inputs of one stage give the inputs of the pilot. -/
theorem pos_stage_body (f : PTm 2) (gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n)
    (h : Γ ⊢[PRAAx] posStageBody f gk Nw Dg G Bc D t k x) :
    Γ ⊢[PRAAx] stageBody f (argumentBody gk) Nw Dg G Bc (excess Nw D) D t k x := by
  let p := ap3 D t k x
  let N := inst3 Nw t p x
  let M := inst3 Nw (succ t) k x
  let K := monus N M
  let d := inst3 Dg t p x
  let B := inst3 Bc t p x
  let y := pairT t x
  have r1 := h.andE₂
  have r2 := r1.andE₂
  have r3 := r2.andE₂
  have r4 := r3.andE₂
  have r5 := r4.andE₂
  have r6 := r5.andE₂
  have r7 := r6.andE₂
  have r8 := r7.andE₂
  have r9 := r8.andE₂
  have r10 := r9.andE₂
  have r11 := r10.andE₂
  have r12 := r11.andE₂
  have hw : Γ ⊢[PRAAx] positiveTerms f N y := h.andE₁
  have ha : Γ ⊢[PRAAx] positiveTerms (argumentBody gk) N y := r1.andE₁
  have hk : Γ ⊢[PRAAx] sourceReady gk y := r2.andE₁
  have hMN : Γ ⊢[PRAAx] le M N := r9.andE₁
  have window : Γ ⊢[PRAAx] N ≐ M+K := eq_add_of_le hMN
  have covered : Γ ⊢[PRAAx] le (M+K) N := le_of_eq_add (d := zero) (window.eqTrans (add_zero _).eqSymm)
  have floor := argument_floor gk M K y (num 32*stepTail B (k+two)) hk r10.andE₁
  have five := five_payment (succ d) p r12.andE₁
  have clock := monus_payment (succ (stepClock B (k+two))) (succ d) p r12.andE₂
  unfold stageBody
  rw [excess_at]
  exact .andI window (.andI (positive_terms_prefix _ _ _ _ covered hw)
    (.andI (positive_terms_prefix _ _ _ _ covered ha) (.andI r3.andE₁ (.andI r4.andE₁ (.andI r5.andE₁
    (.andI r6.andE₁ (.andI r8.andE₁ (.andI r7.andE₁ (.andI five.andE₁ (.andI floor (.andI r11.andE₁
      (.andI five.andE₂ clock.andE₂))))))))))))

/-! ### The iteration and the pole argument -/

/-- At every stage `t < T`, with `k = horizon D T K (t+1) x`: the observation of the stage `t` at
the demand `D(t,k,x)` implies the inputs of the stage `t`. -/
def posObservedInputs (f : PTm 2) (gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    stageObservation f (argumentBody gk) Nw Dg G (var 0)
      (ap3 D (var 0) (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
      (Syn.shift x) ⟶
    posStageBody f gk Nw Dg G Bc D (var 0)
      (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- The iteration from the stage inputs under the observation. -/
theorem pos_observed_iteration (f : PTm 2) (gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] posObservedInputs f gk Nw Dg G Bc D T K x)
    (base : Γ ⊢[PRAAx] stageObservation f (argumentBody gk) Nw Dg G zero (horizon D T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation f (argumentBody gk) Nw Dg G T K x := by
  let h := argumentBody gk
  let A := obsCode f h Nw Dg G
  have step : Γ ⊢[PRAAx] scheduleStep A D T K x := by
    refine .allI (.impI (.impI ?_))
    let X : PTm (n+1) := Syn.shift x
    let k : PTm (n+1) := horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) X
    let p : PTm (n+1) := ap3 D (var 0) k X
    let Δ : List (Fm PTm (n+1)) := observation A (var 0) p X :: lt (var 0) (Syn.shift T) :: Γ.map Fm.shift
    have held : Δ ⊢[PRAAx] observation A (var 0) p X := Prf.hyp0
    have obs := (obs_correct f h Nw Dg G (var 0) p X).iffMp held
    have body : Δ ⊢[PRAAx] posStageBody f gk Nw Dg G Bc D (var 0) k X :=
      (inputs.allOpen.wk.wk.impE Prf.hyp1).impE obs
    have inp := pos_stage_body f gk Nw Dg G Bc D (var 0) k X body
    exact (obs_correct f h Nw Dg G (succ (var 0)) k X).iffMpr
      (stage_step f h Nw Dg G Bc (excess Nw D) D (var 0) k X inp obs)
  exact (obs_correct f h Nw Dg G T K x).iffMp
    (transfer_on_schedule A D T K x ((obs_correct f h Nw Dg G _ _ _).iffMpr base) step)

/-- **The finite pole argument for a weight read through positivity only.** -/
theorem pos_observed_pole_contradiction (f : PTm 2) (gk : Grid) (phase : PTm 2) (Nw Dg G Bc : PTm 3) (D : PR 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (inputs : Γ ⊢[PRAAx] posObservedInputs f gk Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer f (argumentBody gk) (inst3 Dg zero (horizon D T P zero x) x)
        (inst3 Nw zero (horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon D T P zero x) x) (horizon D T P zero x))
    (positive : Γ ⊢[PRAAx] positiveTerms f (inst3 Nw T P x) (pairT T x) ⋏
      positiveTerms (argumentBody gk) (inst3 Nw T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 Dg T P x) (succ (inst3 Dg T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hpay : Γ ⊢[PRAAx] le (num 5*succ (inst3 Dg T P x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 Nw T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase f (argumentBody gk)) (inst3 Nw T P x)
        (pairT (succ (inst3 Dg T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have pay := five_payment (succ (inst3 Dg T P x)) P hpay
  have covered : Γ ⊢[PRAAx] le (inst3 Nw T P x+zero) (inst3 Nw T P x) :=
    le_congr (add_zero _).eqSymm (.eqRefl _) (le_refl _)
  exact witness_contradiction phase f (argumentBody gk) (inst3 Nw T P x) zero (inst3 Dg T P x) (pairT T x)
    (inst3 G T P x) B (monus P (succ (inst3 Dg T P x))) φ
    (positive_terms_prefix _ _ _ _ covered positive.andE₁) (positive_terms_prefix _ _ _ _ covered positive.andE₂)
    hC hcan germ
    (disk_of_coefficients f (argumentBody gk) (inst3 Nw T P x+zero) (inst3 Dg T P x)
      (pairT T x) (inst3 G T P x) P hC pay.andE₁
      (rows_window_congr _ _ (inst3 Dg T P x) (pairT T x) (inst3 G T P x) P (add_zero _).eqSymm
        (pos_observed_iteration f gk Nw Dg G Bc D T P x inputs
          (coefficients_of_disk _ _ _ _ _ _ _ hC₀ initial))))
    pay.andE₂ hc witness

/-! ### The normalised node-source weights -/

/-- **The normalised node-source weights** `w̃_i = w_i · 2^(-ν(snd y))`. -/
abbrev nodeNormWeight (ν : PTm 1) (gd gk : Grid) (s₀ : Inputs) : PTm 2 := scaledBody ν (nodeWeights gd gk s₀)

/-- **Positivity of the normalised node-source quadrature** on every window above the fixed floor, at
any datum `y`. -/
theorem node_norm_positive (ν : PTm 1) (gd gk : Grid) (s₀ : Inputs) (M : PTm 1) (N y : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus y) (scalarAt s₀.twist y))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus y) (scalarAt s₀.twist y))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) y) (integerCutoff gd zero y))
    (clock : Γ ⊢[PRAAx] le (scalarAt gd.gridClock y) (scalarAt s₀.logMin y))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator y))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows gd (le one M) N y)
    (scalar : Γ ⊢[PRAAx] guardRows gd (scalarAtCutoff (liftInputs s₀) (lift (blockOrder gd)) M) N y) :
    Γ ⊢[PRAAx] positiveTerms (nodeNormWeight ν gd gk s₀) N y ⋏ positiveTerms (argumentBody gk) N y :=
  let p := node_positive_window gd gk s₀ M N y srcF srcG floor clock hv unitAtNodes scalar
  .andI (scaled_positive_terms ν _ N y p.andE₁) p.andE₂

/-- **The finite pole argument for the normalised node-source weights**, with the positivity at the
stage `T` discharged from the node-source inputs at `(T, x)`. -/
theorem node_observed_pole_contradiction (ν : PTm 1) (gd gk : Grid) (s₀ : Inputs) (M : PTm 1)
    (phase : PTm 2) (Nw Dg G Bc : PTm 3) (D : PR 3) (T P x B : PTm n) (φ : Fm PTm n)
    (inputs : Γ ⊢[PRAAx] posObservedInputs (nodeNormWeight ν gd gk s₀) gk Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (nodeNormWeight ν gd gk s₀) (argumentBody gk) (inst3 Dg zero (horizon D T P zero x) x)
        (inst3 Nw zero (horizon D T P zero x) x) (pairT zero x))
      (inst3 G zero (horizon D T P zero x) x) (horizon D T P zero x))
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus (pairT T x)) (scalarAt s₀.twist (pairT T x)))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus (pairT T x)) (scalarAt s₀.twist (pairT T x)))
    (floor : Γ ⊢[PRAAx] le (scalarAt (blockFloor gd s₀) (pairT T x)) (integerCutoff gd zero (pairT T x)))
    (clock : Γ ⊢[PRAAx] le (scalarAt gd.gridClock (pairT T x)) (scalarAt s₀.logMin (pairT T x)))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator (pairT T x)))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows gd (le one M) (inst3 Nw T P x) (pairT T x))
    (scalar : Γ ⊢[PRAAx] guardRows gd (scalarAtCutoff (liftInputs s₀) (lift (blockOrder gd)) M)
      (inst3 Nw T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 Dg T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 Dg T P x) (succ (inst3 Dg T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (hpay : Γ ⊢[PRAAx] le (num 5*succ (inst3 Dg T P x)) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 Nw T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (nodeNormWeight ν gd gk s₀) (argumentBody gk)) (inst3 Nw T P x)
        (pairT (succ (inst3 Dg T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  pos_observed_pole_contradiction _ gk phase Nw Dg G Bc D T P x B φ inputs hC₀ initial
    (node_norm_positive ν gd gk s₀ M _ _ srcF srcG floor clock hv unitAtNodes scalar)
    hC hcan germ hpay hc witness

#print axioms positive_terms_prefix
#print axioms pos_stage_body
#print axioms pos_observed_iteration
#print axioms pos_observed_pole_contradiction
#print axioms node_norm_positive
#print axioms node_observed_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeSourceChain
