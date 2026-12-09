import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchoredChainArguments

/-!
# One stage of the anchored continuation: the node comparison from the named logarithm

Notation of `AnchoredChainGrid` and `KernelExpPole`: the base grid `g`, the anchor `2^r b`, the
anchored grid `g' = anchorGrid g r` (nodes `n_i` of `g`, denominator `b' = 2^r b`, log clock `p`,
mesh `m' = 4 · 2^(p∸(v+r))`), the anchored stage family with weights
`w_i(t) = ρ_i · (1/n_i) · κ'_i(J_t)` (density and Jacobian of `stageGrid g`, kernel
`κ'(J) = sample(q, n_i, 2^r b, J, W)` of `stageGrid g'`) and arguments
`a'_i = (u/v') logPoint(n_i, 2^r b, m', H)`. For a cap program `cap`, a slack `extra`, the demand
`D = demand cap extra`, a stage `t` and a demand `k` of the stage `t+1`:
`M = windowProgram (anchoredStage g r) cap (t+1, k, x)` (the window of the stage `t+1`),
`N = windowProgram (anchoredStage g r) cap (t, D(t,k,x), x)`, `R = taylorRadius cap (stageGrid g) t k x`.

## The logarithm at the anchor

The anchored grid is a grid, so the comparison of `KernelExpLog` applies to it verbatim: its
`logGuard g' M R s x` reads `1 ≤ v'`, `m' (n_M + 2^r b) ≤ H` and
`3^(R+1) · 8u · 2^(s+1) ≤ 2^(p∸(v+r)) · 2v'`, and its `windowLog g' M t d s x` is the comparison of
the anchored kernel `κ'` with the truncated exponential of `(u/v') λ'_i/2`,
`λ'_i = GaussianPositiveRationalLogarithm.sample (p∸(v+r)) n_i (2^r b)` the named logarithm of
`n_i/(2^r b)`. The harmonic log at the anchor is compared with the named log by ONE application of
`log_against_name` at the clock `p ∸ (v+r)` (error `8/2^(p∸(v+r))`), because the anchored grid
carries its own mesh `m'`; the brief's route through the difference of two named logs at the mesh
`m` (error `16/2^(p∸v)`) is not needed.

Proved here, as object derivations for free terms:

* `anchored_window_shift_of_log`: `KernelExpWeights.windowShift g' M t (d+1) s x` (the comparison of
  `κ'` with the harmonic anchored argument) from `windowLog g' M t d s x`, `logGuard g' M R s x`,
  and the half-argument bound of `AnchoredChainArguments.half_bounded_anchored` (under
  `sourceReady g x`, `v + r ≤ p`, `anchorRoom`, `1 ≤ u`);
* `anchored_node_weight_exp`, `anchored_stage_kernel_exp`: the weight comparison
  `|w_i(t+1) - w_i(t) E_K(a'_i(t)/2)| ≤ w_i(t)/2^s` (`NodeArgumentsReduction.nodeKernelExp` for the
  anchored bodies) from `windowShift g' M t K s x`, `sourceReady (stageGrid g) (t,x)`,
  `nearRows (stageGrid g) M (t,x)` and the non-saturation `kernelUnsaturated g' t x` (which is
  `kernelUnsaturated g t x`: the kernel exponent and the shift are those of `g`). The density and
  the Jacobian are common to the two stages; only the kernel moves;
* `anchored_stage_exp_of_log`: the anchored copy of `KernelExpPole.stage_exp_of_log`, i.e. the node
  input of the stage `t`, `nodeKernelExp (anchoredWeightBody g r) (anchoredArgumentBody g r) M (d+1)
  (t,x) (t+1,x) (s+1)`, from the density inputs `densityInputs (stageGrid g) (windowProgram
  (anchoredStage g r) cap) D t k x` of the UNANCHORED stage family on the anchored window, `1 ≤ u`,
  `clockRoom`, `anchorRoom`, the non-saturation, `logGuard g' M R (s+1) x` and
  `windowLog g' M t d (s+1) x`. The guard `offsetRoom` (`o ≤ b`, false on the frozen block grid)
  is gone; it is replaced by `anchorRoom` (`2^r b ≤ b + o ≤ 2 · 2^r b`).

Not proved here: the displayed hypotheses. `windowLog g'` (the comparison of the representative
with the named-log argument at the anchor) is open, as `windowLog g₀` is in `KernelExpPole`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainStage

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen density kernel argument argumentBody
  argument_body_at sourceReady subst_sourceReady nearRows nearAt)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleAssembly (densityInputs)
open ActualScheduleClock (demand)
open ActualScheduleWindow (windowProgram window_guard)
open ActualScheduleFamily (stageGrid scalar_congr kernel_step kernel_numerator_at kernel_denominator_at)
open KernelNodesTerm (halfPoint)
open KernelNodesIdentity (truncatedExp)
open KernelNodesWeighted (relative relative_congr relative_scale)
open KernelNodesStage (stage_argument)
open NodeArgumentsHarmonic (halfBounded)
open NodeArgumentsReduction (nodeKernelExp near_rows_mono)
open SlackScheduleProgram (taylorRadius)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)
open KernelExpWeights (shiftComparison stepNumerator stepShift stepDenominator windowShift sample_congr
  stage_kernel stage_node_num node_den_congr node_num_congr density_step density_positive regroup_weight
  regroup_exp)
open KernelExpLog (logGuard windowLog window_shift_of_log)
open KernelExpPole (half_bounded_base)
open AnchoredChainGrid (anchorGrid anchorRoom clockRoom anchoredStage anchoredWeightBody anchoredArgumentBody
  split_weight_body_at base_ready_of_stage)
open AnchoredChainArguments (half_bounded_anchored)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The logarithm at the anchor -/

/-- **The kernel comparison with the anchored harmonic argument** from the one with the named
logarithm at the anchor, on the window of the stage `t+1`. -/
theorem anchored_window_shift_of_log (g : Grid) (r : PTm 1) (cap : PTm 2) (t k d s x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hc : Γ ⊢[PRAAx] clockRoom g r x) (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (pos : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (guard : Γ ⊢[PRAAx] logGuard (anchorGrid g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      (taylorRadius cap (anchoredStage g r) t k x) s x)
    (log : Γ ⊢[PRAAx] windowLog (anchorGrid g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x) t d s x) :
    Γ ⊢[PRAAx] windowShift (anchorGrid g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x) t (succ d) s x :=
  window_shift_of_log (anchorGrid g r) _ t d s _ x
    (half_bounded_base (anchorGrid g r) _ t x _ (half_bounded_anchored g r cap t k x hs hc room pos)) guard log

/-! ### The weights -/

/-- One node of the anchored stage family: the weight comparison between the stages `t+1` and `t`
from the comparison of the anchored representative at the node. -/
theorem anchored_node_weight_exp (g : Grid) (r : PTm 1) (i t x K s : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT t x))
    (hn : Γ ⊢[PRAAx] nearAt (stageGrid g) i (pairT t x))
    (room : Γ ⊢[PRAAx] kernelUnsaturated (anchorGrid g r) t x)
    (shift : Γ ⊢[PRAAx] shiftComparison (scalarAt (anchorGrid g r).kernelClock x) (nodeNum (anchorGrid g r) i x)
      (nodeDen (anchorGrid g r) x) (stepNumerator (anchorGrid g r) t x) (stepShift (anchorGrid g r) x)
      (stepDenominator (anchorGrid g r) x) (halfPoint (argument (anchorGrid g r) i x)) K s) :
    Γ ⊢[PRAAx] relative (inst2 (anchoredWeightBody g r) i (pairT (succ t) x))
      (qmul (inst2 (anchoredWeightBody g r) i (pairT t x))
        (truncatedExp (halfPoint (inst2 (anchoredArgumentBody g r) i (pairT t x))) K))
      (inst2 (anchoredWeightBody g r) i (pairT t x)) (radiusPoint one (unit s)) := by
  rw [split_weight_body_at, split_weight_body_at, argument_body_at]
  let gk := anchorGrid g r
  let q := scalarAt gk.kernelClock x
  let N := nodeNum gk i x
  let b := nodeDen gk x
  let J := stepNumerator gk t x
  let c := stepShift gk x
  let W := stepDenominator gk x
  let κ₁ := sample q N b J W
  let κ₀ := sample q N b (J+c) W
  let E := truncatedExp (halfPoint (argument gk i x)) K
  let D := density (stageGrid g) i (pairT t x)
  let R := radiusPoint one (nodeNum g i x)
  have h1 : Γ ⊢[PRAAx] sndT (pairT (succ t) x) ≐ x := snd_pair _ _
  have h0 : Γ ⊢[PRAAx] sndT (pairT t x) ≐ x := snd_pair _ _
  have k1 : Γ ⊢[PRAAx] kernel (stageGrid gk) i (pairT (succ t) x) ≐ κ₁ := by
    rw [stage_kernel]
    exact sample_congr (scalar_congr _ h1) (node_num_congr gk i h1) (node_den_congr gk h1)
      (kernel_numerator_at gk (succ t) x) (kernel_denominator_at gk (succ t) x)
  have k0 : Γ ⊢[PRAAx] kernel (stageGrid gk) i (pairT t x) ≐ κ₀ := by
    rw [stage_kernel]
    exact sample_congr (scalar_congr _ h0) (node_num_congr gk i h0) (node_den_congr gk h0)
      ((kernel_step gk t x room).eqTrans (congrAdd (kernel_numerator_at gk (succ t) x) (.eqRefl _)))
      (kernel_denominator_at gk t x)
  have r1 : Γ ⊢[PRAAx] radiusPoint one (nodeNum (stageGrid g) i (pairT (succ t) x)) ≐ R := by
    rw [stage_node_num]
    exact radius_congr (.eqRefl one) (node_num_congr g i h1)
  have r0 : Γ ⊢[PRAAx] radiusPoint one (nodeNum (stageGrid g) i (pairT t x)) ≐ R := by
    rw [stage_node_num]
    exact radius_congr (.eqRefl one) (node_num_congr g i h0)
  have d1 : Γ ⊢[PRAAx] density (stageGrid g) i (pairT (succ t) x) ≐ D := density_step g i t x
  have a0 : Γ ⊢[PRAAx] argument (stageGrid gk) i (pairT t x) ≐ argument gk i x := by
    rw [stage_argument]
    have e := congrInst2 (Γ := Γ) (argumentBody gk) (.eqRefl i) h0
    simpa only [argument_body_at] using e
  have eE : Γ ⊢[PRAAx] truncatedExp (halfPoint (argument (stageGrid gk) i (pairT t x))) K ≐ E := by
    ipra_congr (truncatedExp (halfPoint (var 0)) (var 1) : PTm 2) with [a0, Prf.eqRefl K]
  have hD : Γ ⊢[PRAAx] positive D := density_positive (stageGrid g) i (pairT t x) hs hn
  have hN : Γ ⊢[PRAAx] le one (nodeNum g i x) := le_trans (unit_positive _) (le_add_right _ _)
  have hR : Γ ⊢[PRAAx] positive R := actual_positive_fraction one _ hN
  exact relative_congr
    ((regroup_weight D R κ₁).eqSymm.eqTrans (qmul_congr d1.eqSymm (qmul_congr r1.eqSymm k1.eqSymm)))
    ((regroup_exp D R κ₀ E).eqSymm.eqTrans
      (qmul_congr (qmul_congr (.eqRefl D) (qmul_congr r0.eqSymm k0.eqSymm)) eE.eqSymm))
    ((regroup_weight D R κ₀).eqSymm.eqTrans (qmul_congr (.eqRefl D) (qmul_congr r0.eqSymm k0.eqSymm)))
    (.eqRefl _) (relative_scale _ _ _ _ (qmul D R) shift (positive_multiply _ _ hD hR))

/-- `nodeKernelExp` for the anchored stage family between `(t,x)` and `(t+1,x)` on the window `M`. -/
theorem anchored_stage_kernel_exp (g : Grid) (r : PTm 1) (M t K s x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT t x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g) M (pairT t x))
    (room : Γ ⊢[PRAAx] kernelUnsaturated (anchorGrid g r) t x)
    (shift : Γ ⊢[PRAAx] windowShift (anchorGrid g r) M t K s x) :
    Γ ⊢[PRAAx] nodeKernelExp (anchoredWeightBody g r) (anchoredArgumentBody g r) M K
      (pairT t x) (pairT (succ t) x) s := by
  unfold nodeKernelExp
  ipra_enter [hi] with [hs, room] using [subst_sourceReady, subst_pairT, kernelUnsaturated,
    subst_kernelRoom, ConciseIPRA.PTm.subst_succ]
  have near := hn.allOpen.wk.impE hi
  simp only [Syn.shift, subst_pairT] at near
  simpa only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_succ] using
    anchored_node_weight_exp g r (var 0) (Syn.shift t) (Syn.shift x) (Syn.shift K) (Syn.shift s) hs near room
      (shift.allOpen.wk.impE hi)

/-! ### One stage -/

/-- **The node input of one anchored stage**: the anchored copy of `KernelExpPole.stage_exp_of_log`,
with the offset guard replaced by `anchorRoom` and `clockRoom`, and the density inputs those of the
unanchored stage family on the anchored window. -/
theorem anchored_stage_exp_of_log (g : Grid) (r : PTm 1) (cap : PTm 2) (extra : PTm 3) (t k x d s : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs (stageGrid g) (windowProgram (anchoredStage g r) cap) (demand cap extra) t k x)
    (pos : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hc : Γ ⊢[PRAAx] clockRoom g r x) (room : Γ ⊢[PRAAx] anchorRoom g r x)
    (sat : Γ ⊢[PRAAx] kernelUnsaturated (anchorGrid g r) t x)
    (guard : Γ ⊢[PRAAx] logGuard (anchorGrid g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      (taylorRadius cap (anchoredStage g r) t k x) (succ s) x)
    (log : Γ ⊢[PRAAx] windowLog (anchorGrid g r) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x)
      t d (succ s) x) :
    Γ ⊢[PRAAx] nodeKernelExp (anchoredWeightBody g r) (anchoredArgumentBody g r)
      (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x) (succ d) (pairT t x) (pairT (succ t) x) (succ s) := by
  have hs : Γ ⊢[PRAAx] sourceReady (stageGrid g) (pairT t x) := density.andE₁
  have hn := near_rows_mono (stageGrid g) (inst3 (windowProgram (anchoredStage g r) cap) (succ t) k x) _ (pairT t x)
    (window_guard (anchoredStage g r) cap extra t k x) density.andE₂
  have shift := anchored_window_shift_of_log g r cap t k d (succ s) x (base_ready_of_stage g t x hs) hc room pos
    guard log
  exact anchored_stage_kernel_exp g r _ t (succ d) (succ s) x hs hn sat shift

#print axioms anchored_window_shift_of_log
#print axioms anchored_node_weight_exp
#print axioms anchored_stage_kernel_exp
#print axioms anchored_stage_exp_of_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchoredChainStage
