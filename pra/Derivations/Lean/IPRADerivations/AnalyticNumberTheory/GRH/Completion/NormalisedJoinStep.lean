import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesReduction

/-!
# The normalised split quadrature: weights scaled by `2^(-ν)`, and its continuation step

Notation of `SplitChainStep`: density grid `gd`, kernel grid `gk`, split weights
`w_i = ρ_i(gd) · (1/n_i(gd)) · κ_i(gk)` (`splitWeightBody gd gk`), arguments `a_i` of `gk`. The
data of the stage family are packed, `y = (t, x)`.

## The normalisation

For a program `ν` of the datum the **normalised weight** of the node `i` at the packed datum `y` is

  `w̃_i(y) = w_i(y) · 2^(-ν(snd y))`         (`scaledBody ν f = f · scaleBody ν`),

so at `y = (t, x)` the factor `2^(-ν(x))` does not depend on the stage `t`. The anchored weights of
the joined grid carry the stage-zero mass `≥ 2^(r/2 - O(T u))` (`JoinNoGoCap`), which no cap
independent of the anchor `r` can bound; the normalised quadrature divides it by `2^ν`.

Every input of the pole chain is homogeneous of degree one in the weights except the absolute
constants (`+1`, `+3`) and the absolute errors `2^(-p)`; those are now read on the normalised scale.
The chain itself does not care: the pilot is generic in the weight program and the split chain reads
the weights only through positivity. Proved here, for free terms:

* `scale_body_at`, `scaled_body_at`, `scale_positive`: the factor is the positive rational
  `1/2^(ν(snd y))`;
* `scaled_positive_terms`, `norm_positive_grid`, `norm_positive`: positivity of the normalised
  split quadrature from the same inputs as `split_positive_grid`, `split_positive`;
* `scale_congr`, `scaled_relative`, `scaled_nodes`: the per-node kernel recentring
  `nodeKernelRecentring … s` of `f` gives that of `scaledBody ν f` at the same precision `s` when the
  two data have the same second component (`|c w' - c w E| ≤ c w/2^s`);
* `norm_witness_contradiction`, `normStageBody`, `norm_stage_body`, `normObservedInputs`,
  `norm_observed_iteration`, `norm_observed_pole_contradiction`: the copies of the theorems of
  `SplitChainStep` for the weights `normWeight ν gd gk = scaledBody ν (splitWeightBody gd gk)`.

Not proved here: the displayed hypotheses of each theorem; nothing else is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinStep

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon observation)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianDominantPairAlgebra (radiusPoint radius_congr subst_radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply positive_term positiveTerms subst_positiveTerms)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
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
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open AnchoredChainGrid (splitWeightBody split_positive_grid)
open SplitChainStep (split_positive)
open KernelNodesWeighted (relative relative_congr relative_scale)
open KernelNodesReduction (nodeRow subst_nodeRow nodeKernelRecentring subst_nodeKernelRecentring row_at nodes_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The normalising factor -/

/-- The factor `1/2^(ν(snd y))` at the packed datum `y = var 1` (the node `var 0` is not read). -/
def scaleBody (ν : PTm 1) : PTm 2 := radiusPoint one (pw two (scalarAt ν (sndT (var 1))))

/-- The weight program `f` multiplied by the normalising factor. -/
def scaledBody (ν : PTm 1) (f : PTm 2) : PTm 2 := qmul f (scaleBody ν)

/-- **The normalised split weights**. -/
abbrev normWeight (ν : PTm 1) (gd gk : Grid) : PTm 2 := scaledBody ν (splitWeightBody gd gk)

theorem scale_body_at (ν : PTm 1) (i y : PTm n) :
    inst2 (scaleBody ν) i y = radiusPoint one (pw two (scalarAt ν (sndT y))) := by
  simp [inst2, scaleBody, subst_radiusPoint, subst_scalarAt]

theorem scaled_body_at (ν : PTm 1) (f : PTm 2) (i y : PTm n) :
    inst2 (scaledBody ν f) i y = qmul (inst2 f i y) (inst2 (scaleBody ν) i y) := by
  simp only [inst2, scaledBody, subst_qmul]

theorem scale_positive (ν : PTm 1) (i y : PTm n) : Γ ⊢[PRAAx] positive (inst2 (scaleBody ν) i y) := by
  rw [scale_body_at]
  exact actual_positive_fraction one _ (pw_one_le Common.one_le_two _)

/-- The factor depends only on the second component of the packed datum. -/
theorem scale_congr (ν : PTm 1) (i j y y' : PTm n) (h : Γ ⊢[PRAAx] sndT y ≐ sndT y') :
    Γ ⊢[PRAAx] inst2 (scaleBody ν) i y ≐ inst2 (scaleBody ν) j y' := by
  rw [scale_body_at, scale_body_at]
  have e : Γ ⊢[PRAAx] scalarAt ν (sndT y) ≐ scalarAt ν (sndT y') := Prf.eqCongr ν fun _ => h
  exact radius_congr (.eqRefl one) (congrAp2 powF e (.eqRefl two))

/-- Positivity survives the normalisation. -/
theorem scaled_positive_terms (ν : PTm 1) (f : PTm 2) (N y : PTm n) (h : Γ ⊢[PRAAx] positiveTerms f N y) :
    Γ ⊢[PRAAx] positiveTerms (scaledBody ν f) N y := by
  unfold positiveTerms
  ipra_enter [hi] with [h] using [subst_positiveTerms]
  rw [scaled_body_at]
  exact positive_multiply _ _ (positive_term f _ _ (var 0) h hi) (scale_positive ν (var 0) _)

/-- Positivity of the normalised split quadrature (`split_positive_grid`). -/
theorem norm_positive_grid (ν : PTm 1) (gd gk : Grid) (N x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady gd x)
    (hn : Γ ⊢[PRAAx] nearRows gd N x) (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x)) :
    Γ ⊢[PRAAx] positiveTerms (normWeight ν gd gk) N x ⋏ positiveTerms (argumentBody gk) N x :=
  let p := split_positive_grid gd gk N x hs hn hv
  .andI (scaled_positive_terms ν _ N x p.andE₁) p.andE₂

/-- Positivity of the normalised split quadrature (`split_positive`). -/
theorem norm_positive (ν : PTm 1) (gd gk : Grid) (N y : PTm n) (hs : Γ ⊢[PRAAx] sourceReady gd y)
    (hk : Γ ⊢[PRAAx] sourceReady gk y) (hn : Γ ⊢[PRAAx] nearRows gd N y) :
    Γ ⊢[PRAAx] positiveTerms (normWeight ν gd gk) N y ⋏ positiveTerms (argumentBody gk) N y :=
  let p := split_positive gd gk N y hs hk hn
  .andI (scaled_positive_terms ν _ N y p.andE₁) p.andE₂

/-! ### The per-node recentring is homogeneous -/

/-- One node: `|w' - w E| ≤ w ε` gives `|c w' - (c w) E| ≤ (c w) ε` for the common factor `c`. -/
theorem scaled_relative (ν : PTm 1) (f : PTm 2) (i y y' E ε : PTm n) (hy : Γ ⊢[PRAAx] sndT y' ≐ sndT y)
    (h : Γ ⊢[PRAAx] relative (inst2 f i y') (qmul (inst2 f i y) E) (inst2 f i y) ε) :
    Γ ⊢[PRAAx] relative (inst2 (scaledBody ν f) i y') (qmul (inst2 (scaledBody ν f) i y) E)
      (inst2 (scaledBody ν f) i y) ε := by
  simp only [scaled_body_at]
  let μ := inst2 (scaleBody ν) i y
  let w := inst2 f i y
  have s := relative_scale _ _ _ ε μ h (scale_positive ν i y)
  have re : Γ ⊢[PRAAx] qmul (qmul w E) μ ≐ qmul (qmul w μ) E :=
    (qmul_associative w E μ).eqTrans ((qmul_congr (.eqRefl w) (qmul_commutative E μ)).eqTrans
      (qmul_associative w μ E).eqSymm)
  exact relative_congr (qmul_congr (.eqRefl _) (scale_congr ν i i y y' hy.eqSymm)) re (.eqRefl _) (.eqRefl _) s

/-- **The per-node kernel recentring of the normalised weights** at the same precision. -/
theorem scaled_nodes (ν : PTm 1) (f argument : PTm 2) (M d d' y y' s : PTm n) (hy : Γ ⊢[PRAAx] sndT y' ≐ sndT y)
    (h : Γ ⊢[PRAAx] nodeKernelRecentring f argument M d d' y y' s) :
    Γ ⊢[PRAAx] nodeKernelRecentring (scaledBody ν f) argument M d d' y y' s := by
  unfold nodeKernelRecentring
  ipra_enter [hj] with [h, hy] using [subst_nodeKernelRecentring, LeanProofs.IPRA.subst_sndT]
  have row := nodes_at f argument _ _ _ _ _ _ (var 0) h hj
  unfold nodeRow
  ipra_enter [hi] with [row, hy] using [subst_nodeRow, LeanProofs.IPRA.subst_sndT]
  have r := row_at f argument _ _ _ _ _ _ (var 0) row hi
  simpa [Syn.shift] using scaled_relative ν f (var 0) _ _ _ _ hy r

/-- The finite contradiction on the normalised split quadrature (`actual_witness_contradiction` for a pair of
grids). -/
theorem norm_witness_contradiction (ν : PTm 1) (gd gk : Grid) (phase : PTm 2) (M K d x C B p : PTm n) (φ : Fm PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady gd x) (hn : Γ ⊢[PRAAx] nearRows gd (M+K) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x))
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 4) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer (normWeight ν gd gk) (argumentBody gk) d (M+K) x) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hc : Γ ⊢[PRAAx] phaseBounds phase M x)
    (witness : Γ ⊢[PRAAx] lower (sum (phaseBody phase (normWeight ν gd gk) (argumentBody gk)) M
      (pairT (succ d) x)) (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  have positive := norm_positive_grid ν gd gk (M+K) x hs hn hv
  exact witness_contradiction phase _ _ M K d x C B p φ positive.andE₁ positive.andE₂ hC hcan germ initial
    hpay hc witness

/-! ### The inputs of one stage -/

/-- The inputs at the stage `t` for the demand `k` at the stage `t+1`, on the normalised split quadrature. -/
def normStageBody (ν : PTm 1) (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n) : Fm PTm n :=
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
  chartOverlap (buffer (normWeight ν gd gk) (argumentBody gk) d' M y')
    (buffer (normWeight ν gd gk) (argumentBody gk) d M y) (k+two) ⋏
  le M N ⋏ farNode gk M y (num 32*stepTail B (k+two)) ⋏ le (two*stepTail B (k+two)) (succ d) ⋏
  le (num 5*succ d) p ⋏ le (succ (stepClock B (k+two))+succ d) p

/-- The inputs of one stage on the normalised split quadrature give the inputs of the pilot. -/
theorem norm_stage_body (ν : PTm 1) (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (t k x : PTm n)
    (h : Γ ⊢[PRAAx] normStageBody ν gd gk Nw Dg G Bc D t k x) :
    Γ ⊢[PRAAx] stageBody (normWeight ν gd gk) (argumentBody gk) Nw Dg G Bc (excess Nw D) D t k x := by
  let p := ap3 D t k x
  let N := inst3 Nw t p x
  let M := inst3 Nw (succ t) k x
  let K := monus N M
  let d := inst3 Dg t p x
  let C := inst3 G t p x
  let B := inst3 Bc t p x
  let d' := inst3 Dg (succ t) k x
  let C' := inst3 G (succ t) k x
  let y := pairT t x
  let y' := pairT (succ t) x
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
  have hs : Γ ⊢[PRAAx] sourceReady gd y := h.andE₁
  have hk : Γ ⊢[PRAAx] sourceReady gk y := r1.andE₁
  have hMN : Γ ⊢[PRAAx] le M N := r9.andE₁
  have window : Γ ⊢[PRAAx] N ≐ M+K := eq_add_of_le hMN
  have covered : Γ ⊢[PRAAx] le (M+K) N := le_of_eq_add (d := zero) (window.eqTrans (add_zero _).eqSymm)
  have near : Γ ⊢[PRAAx] nearRows gd (M+K) y := near_prefix gd (M+K) N y covered r2.andE₁
  have positive := norm_positive ν gd gk (M+K) y hs hk near
  have floor := argument_floor gk M K y (num 32*stepTail B (k+two)) hk r10.andE₁
  have five := five_payment (succ d) p r12.andE₁
  have clock := monus_payment (succ (stepClock B (k+two))) (succ d) p r12.andE₂
  have inputs : Γ ⊢[PRAAx] localInputs (normWeight ν gd gk) (argumentBody gk) M K d y C B p d' y' C' k :=
    .andI positive.andE₁ (.andI positive.andE₂ (.andI r3.andE₁ (.andI r4.andE₁ (.andI r5.andE₁ (.andI r6.andE₁
      (.andI r8.andE₁ (.andI r7.andE₁ (.andI five.andE₁ (.andI floor (.andI r11.andE₁
        (.andI five.andE₂ clock.andE₂)))))))))))
  have body : Γ ⊢[PRAAx] (N ≐ M+K) ⋏
      localInputs (normWeight ν gd gk) (argumentBody gk) M K d y C B p d' y' C' k :=
    .andI window inputs
  unfold stageBody
  rw [excess_at]
  exact body

/-! ### The iteration with the stage inputs under the observation of their stage -/

/-- At every stage `t < T`, with `k = horizon D T K (t+1) x`: the observation of the stage `t` at
the demand `D(t,k,x)` implies the split stage inputs of the stage `t`. -/
def normObservedInputs (ν : PTm 1) (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    stageObservation (normWeight ν gd gk) (argumentBody gk) Nw Dg G (var 0)
      (ap3 D (var 0) (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
      (Syn.shift x) ⟶
    normStageBody ν gd gk Nw Dg G Bc D (var 0)
      (horizon D (Syn.shift T) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- The iteration on the normalised split quadrature from the stage inputs under the observation. -/
theorem norm_observed_iteration (ν : PTm 1) (gd gk : Grid) (Nw Dg G Bc : PTm 3) (D : PR 3) (T K x : PTm n)
    (inputs : Γ ⊢[PRAAx] normObservedInputs ν gd gk Nw Dg G Bc D T K x)
    (base : Γ ⊢[PRAAx] stageObservation (normWeight ν gd gk) (argumentBody gk) Nw Dg G zero
      (horizon D T K zero x) x) :
    Γ ⊢[PRAAx] stageObservation (normWeight ν gd gk) (argumentBody gk) Nw Dg G T K x := by
  let f := normWeight ν gd gk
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
    have body : Δ ⊢[PRAAx] normStageBody ν gd gk Nw Dg G Bc D (var 0) k X :=
      (inputs.allOpen.wk.wk.impE Prf.hyp1).impE obs
    have inp := norm_stage_body ν gd gk Nw Dg G Bc D (var 0) k X body
    exact (obs_correct f h Nw Dg G (succ (var 0)) k X).iffMpr
      (stage_step f h Nw Dg G Bc (excess Nw D) D (var 0) k X inp obs)
  exact (obs_correct f h Nw Dg G T K x).iffMp
    (transfer_on_schedule A D T K x ((obs_correct f h Nw Dg G _ _ _).iffMpr base) step)

/-- The finite pole argument on the normalised split quadrature from the stage inputs under the observation of
their stage. -/
theorem norm_observed_pole_contradiction (ν : PTm 1) (gd gk : Grid) (phase : PTm 2) (Nw Dg G Bc : PTm 3) (D : PR 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (inputs : Γ ⊢[PRAAx] normObservedInputs ν gd gk Nw Dg G Bc D T P x)
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon D T P zero x) x) ≐
      succ (inst3 Dg zero (horizon D T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (normWeight ν gd gk) (argumentBody gk) (inst3 Dg zero (horizon D T P zero x) x)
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
      (sum (phaseBody phase (normWeight ν gd gk) (argumentBody gk)) (inst3 Nw T P x)
        (pairT (succ (inst3 Dg T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ := by
  let f := normWeight ν gd gk
  let h := argumentBody gk
  let N := inst3 Nw T P x
  let d := inst3 Dg T P x
  let C := inst3 G T P x
  let y := pairT T x
  let p₀ := horizon D T P zero x
  have pay := five_payment (succ d) P hpay
  have base : Γ ⊢[PRAAx] stageObservation f h Nw Dg G zero p₀ x :=
    coefficients_of_disk f h (inst3 Nw zero p₀ x) (inst3 Dg zero p₀ x) (pairT zero x) (inst3 G zero p₀ x) p₀
      hC₀ initial
  have obs : Γ ⊢[PRAAx] coefficientRows f h N d y C P :=
    norm_observed_iteration ν gd gk Nw Dg G Bc D T P x inputs base
  have obs' : Γ ⊢[PRAAx] coefficientRows f h (N+zero) d y C P :=
    rows_window_congr f h d y C P (add_zero N).eqSymm obs
  have agreement := disk_of_coefficients f h (N+zero) d y C P hC pay.andE₁ obs'
  have near : Γ ⊢[PRAAx] nearRows gd (N+zero) y :=
    near_prefix gd (N+zero) N y (le_congr (add_zero N).eqSymm (.eqRefl _) (le_refl N)) hn
  exact norm_witness_contradiction ν gd gk phase N zero d y C B (monus P (succ d)) φ hs near hv hC hcan germ
    agreement pay.andE₂ hc witness

#print axioms scaled_nodes
#print axioms norm_witness_contradiction
#print axioms norm_stage_body
#print axioms norm_observed_iteration
#print axioms norm_observed_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NormalisedJoinStep
