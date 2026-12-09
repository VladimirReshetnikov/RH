import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitChainPole
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoinWindows

/-!
# The anchored stage weights with a density read at the base datum

Notation of `AnchoredChainGrid`: a base grid `G` (nodes `a_i = b + o + i`), an anchor exponent `r`,
the anchored stage family `gk = anchoredStage G r` (kernels and arguments measured from `2^r b`). The
anchored weights of the split chain are `ρ_i(t,x) · (1/a_i) · κ'_i(t,x)` with the density of
`stageGrid G`. Here the density is an arbitrary row program `ρ : PTm 2` of the node and the BASE
datum, read at the second coordinate of the stage datum `y = (t, x)`:

  `w_i(y) = ρ(i, snd y) · (1/a_i(snd y)) · κ'_i(y)`              (`rhoWeight ρ G r`).

The density does not move with the stage (it reads `snd y` only), so the per-node comparison of the
weights of the stages `t+1` and `t` is that of the kernels scaled by the common positive factor
`ρ_i (1/a_i)`, exactly as in `AnchoredChainStage`. The node-source density
`NodeJoinCap.nodeDensityBody` is such a program.

Proved here, as object derivations for free terms:

* `rho_weight_at`: the reading of the weight;
* `rho_positive`: positivity of the weights at `(t, x)` and of the arguments on a window `N` from the
  positivity of `ρ` on `N` at `x` and `1 ≤ v'`;
* `rho_node_weight_exp`, `rho_stage_kernel_exp`, `rho_stage_exp_of_log`: the copies of
  `AnchoredChainStage.anchored_node_weight_exp`, `anchored_stage_kernel_exp`,
  `anchored_stage_exp_of_log`, with the density inputs replaced by the positivity of `ρ`;
* `rho_node_recentring`, `rho_recentring_of_log`: the copies of
  `SplitChainAnchored.anchored_node_recentring`, `SplitChainPole.anchored_recentring_of_log`.

Not proved here: the displayed hypotheses of each theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr subst_radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply positive_congr positiveTerms positive_term
  subst_positiveTerms)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel argument argumentBody argument_body_at
  sourceReady subst_sourceReady)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleAssembly (densityInputs)
open ActualScheduleClock (demand degreeProgram)
open ActualScheduleWindow (windowProgram window_guard)
open ActualScheduleFamily (stageGrid at_stage scalar_congr kernel_step kernel_numerator_at kernel_denominator_at)
open KernelNodesTerm (halfPoint)
open KernelNodesIdentity (truncatedExp)
open KernelNodesWeighted (relative relative_congr relative_scale)
open KernelNodesStage (stage_argument)
open KernelNodesReduction (nodeKernelRecentring)
open NodeArgumentsReduction (nodeKernelExp radius_positive recentring_of_exp)
open SlackScheduleProgram (taylorSlack taylorRadius nodePrecision degree_gap)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)
open KernelExpWeights (shiftComparison stepNumerator stepShift stepDenominator windowShift sample_congr
  stage_kernel stage_node_num node_den_congr node_num_congr regroup_weight regroup_exp)
open KernelExpLog (logGuard windowLog)
open AnchoredChainGrid (anchorGrid anchorRoom clockRoom anchoredStage argument_positive_row)
open AnchoredChainArguments (half_bounded_anchored)
open AnchoredChainStage (anchored_window_shift_of_log)
open NearRowsBlockGrid (liftRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The weight -/

/-- **The anchored stage weight with the density `ρ` read at the base datum.** -/
def rhoWeight (ρ : PTm 2) (G : Grid) (r : PTm 1) : PTm 2 :=
  qmul (liftRow ρ) (qmul (radiusPoint one (nodeNum (stageGrid G) (var 0) (var 1)))
    (kernel (anchoredStage G r) (var 0) (var 1)))

theorem lift_row_at (ρ : PTm 2) (i y : PTm n) : inst2 (liftRow ρ) i y = inst2 ρ i (sndT y) := by
  simp only [liftRow, inst2, Syn.subst_subst]
  congr 1
  funext j
  fin_cases j <;> simp [subst_sndT]

theorem rho_weight_at (ρ : PTm 2) (G : Grid) (r : PTm 1) (i y : PTm n) :
    inst2 (rhoWeight ρ G r) i y =
      qmul (inst2 ρ i (sndT y)) (qmul (radiusPoint one (nodeNum (stageGrid G) i y)) (kernel (anchoredStage G r) i y)) := by
  rw [← lift_row_at]
  simp [inst2,rhoWeight,kernel,nodeDen,nodeNum,subst_scalarAt,subst_qmul,subst_radiusPoint,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample,
    PrimeRemainderPositiveLaplaceExponentialRepresentative.data,PrimeRemainderPositiveLaplaceRationalExponential.subst_data]

/-! ### Positivity -/

/-- One weight at `(t, x)` is a nonnegative real when `ρ_i(x)` is. -/
theorem rho_positive_row (ρ : PTm 2) (G : Grid) (r : PTm 1) (i t x : PTm n)
    (hD : Γ ⊢[PRAAx] positive (inst2 ρ i x)) :
    Γ ⊢[PRAAx] positive (inst2 (rhoWeight ρ G r) i (pairT t x)) := by
  rw [rho_weight_at]
  have hD' : Γ ⊢[PRAAx] positive (inst2 ρ i (sndT (pairT t x))) :=
    positive_congr (congrInst2 ρ (.eqRefl i) (snd_pair t x)).eqSymm hD
  have ha : Γ ⊢[PRAAx] le one (nodeNum (stageGrid G) i (pairT t x)) := le_trans (unit_positive _) (le_add_right _ _)
  have jac := actual_positive_fraction one (nodeNum (stageGrid G) i (pairT t x)) ha
  have exp : Γ ⊢[PRAAx] positive (kernel (anchoredStage G r) i (pairT t x)) :=
    PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive
      (scalarAt (anchoredStage G r).kernelClock (pairT t x)) (nodeNum (anchoredStage G r) i (pairT t x))
      (nodeDen (anchoredStage G r) (pairT t x)) (scalarAt (anchoredStage G r).kernelNumerator (pairT t x))
      (scalarAt (anchoredStage G r).kernelDenominator (pairT t x))
  exact positive_multiply _ _ hD' (positive_multiply _ _ jac exp)

/-- **Positivity of the anchored weights and arguments at `(t, x)`** on the window `N` from the
positivity of `ρ` on `N` at `x` and `1 ≤ v'`. -/
theorem rho_positive (ρ : PTm 2) (G : Grid) (r : PTm 1) (N t x : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ N x) (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x)) :
    Γ ⊢[PRAAx] positiveTerms (rhoWeight ρ G r) N (pairT t x) ⋏
      positiveTerms (argumentBody (anchoredStage G r)) N (pairT t x) := by
  have hv' : Γ ⊢[PRAAx] le one (scalarAt (anchoredStage G r).shiftDenominator (pairT t x)) :=
    le_congr (.eqRefl _) (at_stage G.shiftDenominator t x).eqSymm hv
  refine .andI ?_ ?_
  · unfold positiveTerms
    ipra_enter [hi] with [hρ] using [subst_positiveTerms, subst_pairT]
    exact rho_positive_row ρ G r (var 0) _ _ (positive_term ρ _ _ (var 0) hρ hi)
  · unfold positiveTerms
    ipra_enter [hi] with [hv'] using [subst_scalarAt, subst_pairT]
    rw [argument_body_at]
    exact argument_positive_row (anchoredStage G r) (var 0) _ hv'

/-! ### The per-node comparison -/

/-- One node: the weight comparison between the stages `t+1` and `t` from the comparison of the
anchored representative at the node. -/
theorem rho_node_weight_exp (ρ : PTm 2) (G : Grid) (r : PTm 1) (i t x K s : PTm n)
    (hD : Γ ⊢[PRAAx] positive (inst2 ρ i x))
    (room : Γ ⊢[PRAAx] kernelUnsaturated (anchorGrid G r) t x)
    (shift : Γ ⊢[PRAAx] shiftComparison (scalarAt (anchorGrid G r).kernelClock x) (nodeNum (anchorGrid G r) i x)
      (nodeDen (anchorGrid G r) x) (stepNumerator (anchorGrid G r) t x) (stepShift (anchorGrid G r) x)
      (stepDenominator (anchorGrid G r) x) (halfPoint (argument (anchorGrid G r) i x)) K s) :
    Γ ⊢[PRAAx] relative (inst2 (rhoWeight ρ G r) i (pairT (succ t) x))
      (qmul (inst2 (rhoWeight ρ G r) i (pairT t x))
        (truncatedExp (halfPoint (inst2 (argumentBody (anchoredStage G r)) i (pairT t x))) K))
      (inst2 (rhoWeight ρ G r) i (pairT t x)) (radiusPoint one (unit s)) := by
  rw [rho_weight_at, rho_weight_at, argument_body_at]
  let gk := anchorGrid G r
  let q := scalarAt gk.kernelClock x
  let N := nodeNum gk i x
  let b := nodeDen gk x
  let J := stepNumerator gk t x
  let c := stepShift gk x
  let W := stepDenominator gk x
  let κ₁ := sample q N b J W
  let κ₀ := sample q N b (J+c) W
  let E := truncatedExp (halfPoint (argument gk i x)) K
  let D := inst2 ρ i x
  let R := radiusPoint one (nodeNum G i x)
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
  have r1 : Γ ⊢[PRAAx] radiusPoint one (nodeNum (stageGrid G) i (pairT (succ t) x)) ≐ R := by
    rw [stage_node_num]
    exact radius_congr (.eqRefl one) (node_num_congr G i h1)
  have r0 : Γ ⊢[PRAAx] radiusPoint one (nodeNum (stageGrid G) i (pairT t x)) ≐ R := by
    rw [stage_node_num]
    exact radius_congr (.eqRefl one) (node_num_congr G i h0)
  have d1 : Γ ⊢[PRAAx] inst2 ρ i (sndT (pairT (succ t) x)) ≐ D := congrInst2 ρ (.eqRefl i) h1
  have d0 : Γ ⊢[PRAAx] inst2 ρ i (sndT (pairT t x)) ≐ D := congrInst2 ρ (.eqRefl i) h0
  have a0 : Γ ⊢[PRAAx] argument (stageGrid gk) i (pairT t x) ≐ argument gk i x := by
    rw [stage_argument]
    have e := congrInst2 (Γ := Γ) (argumentBody gk) (.eqRefl i) h0
    simpa only [argument_body_at] using e
  have eE : Γ ⊢[PRAAx] truncatedExp (halfPoint (argument (stageGrid gk) i (pairT t x))) K ≐ E := by
    ipra_congr (truncatedExp (halfPoint (var 0)) (var 1) : PTm 2) with [a0, Prf.eqRefl K]
  have hN : Γ ⊢[PRAAx] le one (nodeNum G i x) := le_trans (unit_positive _) (le_add_right _ _)
  have hR : Γ ⊢[PRAAx] positive R := actual_positive_fraction one _ hN
  exact relative_congr
    ((regroup_weight D R κ₁).eqSymm.eqTrans (qmul_congr d1.eqSymm (qmul_congr r1.eqSymm k1.eqSymm)))
    ((regroup_exp D R κ₀ E).eqSymm.eqTrans
      (qmul_congr (qmul_congr d0.eqSymm (qmul_congr r0.eqSymm k0.eqSymm)) eE.eqSymm))
    ((regroup_weight D R κ₀).eqSymm.eqTrans (qmul_congr d0.eqSymm (qmul_congr r0.eqSymm k0.eqSymm)))
    (.eqRefl _) (relative_scale _ _ _ _ (qmul D R) shift (positive_multiply _ _ hD hR))

/-- `nodeKernelExp` for the anchored weights between `(t,x)` and `(t+1,x)` on the window `M`. -/
theorem rho_stage_kernel_exp (ρ : PTm 2) (G : Grid) (r : PTm 1) (M t K s x : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ M x)
    (room : Γ ⊢[PRAAx] kernelUnsaturated (anchorGrid G r) t x)
    (shift : Γ ⊢[PRAAx] windowShift (anchorGrid G r) M t K s x) :
    Γ ⊢[PRAAx] nodeKernelExp (rhoWeight ρ G r) (argumentBody (anchoredStage G r)) M K
      (pairT t x) (pairT (succ t) x) s := by
  unfold nodeKernelExp
  ipra_enter [hi] with [hρ, room] using [subst_positiveTerms, subst_pairT, kernelUnsaturated,
    subst_kernelRoom, ConciseIPRA.PTm.subst_succ]
  have hD := positive_term ρ _ _ (var 0) hρ hi
  simpa only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_succ] using
    rho_node_weight_exp ρ G r (var 0) (Syn.shift t) (Syn.shift x) (Syn.shift K) (Syn.shift s) hD room
      (shift.allOpen.wk.impE hi)

/-- **The node input of one anchored stage** for the weights `rhoWeight ρ G r`. -/
theorem rho_stage_exp_of_log (ρ : PTm 2) (G : Grid) (r : PTm 1) (cap : PTm 2) (t k x d s : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x) x)
    (hs : Γ ⊢[PRAAx] sourceReady G x)
    (pos : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator x))
    (hc : Γ ⊢[PRAAx] clockRoom G r x) (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (sat : Γ ⊢[PRAAx] kernelUnsaturated (anchorGrid G r) t x)
    (guard : Γ ⊢[PRAAx] logGuard (anchorGrid G r) (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x)
      (taylorRadius cap (anchoredStage G r) t k x) (succ s) x)
    (log : Γ ⊢[PRAAx] windowLog (anchorGrid G r) (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x)
      t d (succ s) x) :
    Γ ⊢[PRAAx] nodeKernelExp (rhoWeight ρ G r) (argumentBody (anchoredStage G r))
      (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x) (succ d) (pairT t x) (pairT (succ t) x) (succ s) :=
  rho_stage_kernel_exp ρ G r _ t (succ d) (succ s) x hρ sat
    (anchored_window_shift_of_log G r cap t k d (succ s) x hs hc room pos guard log)

/-- **The per-node kernel recentring of the anchored weights** from the comparison with the long
truncation. -/
theorem rho_node_recentring (ρ : PTm 2) (G : Grid) (r : PTm 1) (cap : PTm 2) (ℓ : PTm 1) (t k x : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x) x)
    (hs : Γ ⊢[PRAAx] sourceReady G x)
    (pos : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator x))
    (hc : Γ ⊢[PRAAx] clockRoom G r x) (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (exp : Γ ⊢[PRAAx] nodeKernelExp (rhoWeight ρ G r) (argumentBody (anchoredStage G r))
      (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x)
      (succ (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid G) ℓ)) t k x) x))
      (pairT t x) (pairT (succ t) x)
      (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x))) :
    Γ ⊢[PRAAx] nodeKernelRecentring (rhoWeight ρ G r) (argumentBody (anchoredStage G r))
      (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid G) ℓ)) t k x) x)
      (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x)
      (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x) := by
  have positive := rho_positive ρ G r _ t x hρ hs.andE₂.andE₂.andE₁
  exact recentring_of_exp _ _ _ _ _ _ _ _ (taylorRadius cap (anchoredStage G r) t k x) positive.andE₁
    positive.andE₂ (half_bounded_anchored G r cap t k x hs hc room pos)
    (radius_positive cap (anchoredStage G r) t k x) (degree_gap cap (stageGrid G) ℓ t k x) exp

/-- **One stage of the anchored weights**: the per-node kernel recentring at the precision `s` from
the positivity of `ρ` on the window of the stage `t+1`, `sourceReady G x`, `1 ≤ u`, `clockRoom`,
`anchorRoom`, the non-saturation and the anchored log inputs. -/
theorem rho_recentring_of_log (ρ : PTm 2) (G : Grid) (r : PTm 1) (cap : PTm 2) (ℓ : PTm 1) (t k x : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x) x)
    (hs : Γ ⊢[PRAAx] sourceReady G x)
    (pos : Γ ⊢[PRAAx] le one (scalarAt G.shiftNumerator x))
    (hc : Γ ⊢[PRAAx] clockRoom G r x) (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (sat : Γ ⊢[PRAAx] kernelUnsaturated G t x)
    (guard : Γ ⊢[PRAAx] logGuard (anchorGrid G r) (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x)
      (taylorRadius cap (anchoredStage G r) t k x) (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x)) x)
    (log : Γ ⊢[PRAAx] windowLog (anchorGrid G r) (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x) t
      (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid G) ℓ)) t k x) x)
      (succ (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x)) x) :
    Γ ⊢[PRAAx] nodeKernelRecentring (rhoWeight ρ G r) (argumentBody (anchoredStage G r))
      (inst3 (windowProgram (anchoredStage G r) cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap (taylorSlack cap (stageGrid G) ℓ)) t k x) x)
      (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x)
      (nodePrecision ℓ k (inst3 degreeProgram (succ t) k x) x) :=
  rho_node_recentring ρ G r cap ℓ t k x hρ hs pos hc room
    (rho_stage_exp_of_log ρ G r cap t k x _ _ hρ hs pos hc room sat guard log)

#print axioms rho_weight_at
#print axioms rho_positive
#print axioms rho_node_weight_exp
#print axioms rho_stage_kernel_exp
#print axioms rho_stage_exp_of_log
#print axioms rho_node_recentring
#print axioms rho_recentring_of_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeJoinWeight
