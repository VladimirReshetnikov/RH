import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadCapRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermCentre
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapWindow

/-!
# The rows of the negative half of the head of the continuation

Notation of `HeadGermNodes` and `HeadCapRange`: the base grid `g` (`b = 2^v`, shift `u/v'`, kernel
exponent `j_k/w`), the configuration `s₀`, `L = blockFloor g s₀`, `r = nodeExp g s₀`
(`L + 1 ≤ 2^(r+1)`), the head grid `Hg = headGrid g s₀ c T P` (nodes `a_i = b + i`, `i < b·L`), its
anchored stage family with the anchor exponent `0`, `gk = anchoredStage Hg 0`, the weights of the
negative half

  `wm_i(t,x) = ρ⁻_i(x)·(1/a_i)·κ_i(t,x)`,   `κ_i(t,x) = kernel gk i (t,x) = sample(q, a_i, b, J_t, W)`

(`headNegWeight g s₀ c T P`), the arguments `am_i(t,x) = (u/v')·logPoint(a_i, b, ·)`
(`headArgument g s₀ c T P`) and the constant `Cm = headCap g s₀ x = 2·(r + 1) + 8 + C(x)`.

## Results (arbitrary terms, arbitrary context; `t` an arbitrary stage)

* `head_stage_den`, `head_stage_node`: at the stage datum `(t,x)` the kernel grid has the denominator
  `b` and the nodes of the head grid (the anchor `2^0·b` is the denominator of the head grid);
* `head_argument_cap`: `|am_i(t,x)| ≤ u·(r + 1)` at every node `i < b·L`, from `1 ≤ v'`;
* `head_weight_cap`: `|wm_i(t,x)| ≤ Cm·K/b` at every node `i < b·L` with `|κ_i(t,x)| ≤ K`, from
  `srcF`, the clock floor and `L + 1 ≤ externalCutoff(s₀)(x)` (`HeadCapRange.head_remainder_cap`;
  the Jacobian `1/a_i` cancels the node);
* `head_neg_rows`: **`rowsW`** of `PositivityBoundHeaded.headed_centre_upper`:
  `summandsBounded (headNegWeight g s₀ c T P) (inst1 (headCount g s₀) x) (t,x) (Cm·K) b`, from the
  same and the kernel cap `|κ_i(t,x)| ≤ K` on the node range of the head (`kcap`);
* `head_arg_rows`: **`rowsA`**:
  `summandsBounded (headArgument g s₀ c T P) (inst1 (headCount g s₀) x) (t,x) (u·(r + 1)) 1`;
* `head_kernel_cap`: the kernel cap with `K = 4` on the node range of the head from `1 ≤ w`, `1 ≤ v'`
  and the kernel guard `KernelCapWindow.kernelGuard gk (b·L) (t,x)` (`powerCost(a_i, b, J_t, 2W) ≤ 2^q`
  at every node of the head);
* `head_neg_rows_guarded`: `rowsW` with `Wn = Cm·4`, `Wd = b` from the kernel guard;
* `head_neg_centre_bound`: `|Hm_t(0)| ≤ b·L·(Cm·K)/b` for the negative half of the head at every
  degree (`HeadGermCentre.half_centre_bound` with the two rows): the bound `Bm = headCount·Wn/Wd`.

So `Wn = headCap g s₀ x·K`, `Wd = nodeDen g x = 2^v`, `Aarg = u·(r + 1)`.

Not proved here (explicit hypotheses):
* `hExt`: `L(x) + 1 ≤ externalCutoff(s₀)(x)` (a free field of the configuration, `HeadCapHorizon`);
* `kcap`: the kernel cap on the node range of the head at the stage datum, or in the guarded forms
  the kernel guard of the head grid at that datum. The kernel clock of the grid of the continuation
  is raised by the costs of the nodes of the stage-zero WINDOW (`NodeJoinGrid.nodeDecayRaise`); no
  payment of the costs `powerCost(a_i, b, J_t, 2W)` of the head nodes `b ≤ a_i < b·(L+1)` at the
  stage `t` is in the tree;
* `srcF`, the clock floor `v(x) ≤ logMin(s₀)(x)`, `1 ≤ v'` (and `1 ≤ w` in the guarded forms): the
  hypotheses of the same names of `PositivityBoundHeaded.headed_centre_upper`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianScalarExponentialProductTail (termsBounded subst_termsBounded term_bound_at)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel argument argumentBody
  argument_body_at)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid at_stage kernel_denominator_at)
open BlockCoverStage (node_den_stage)
open BlockNodesLift (subst_source)
open BlockNodesGuard (blockFloor)
open KernelExpWeights (stage_node_num node_num_congr node_den_congr)
open AnchoredChainGrid (anchorGrid anchor_den_at anchor_node_num anchoredStage)
open JoinNoGoMass (kernelBody kernel_body_at)
open DensityUpperMass (kernelCap)
open DecayCapDisk (argument_cap)
open KernelCapWindow (kernelGuard window_cap)
open NodeJoinWeight (rhoWeight)
open NodeJoinGrid (nodeExp)
open NodeJoinMass (stage_node_den rho_weight_decay)
open AgreementEndpointCentre (centrePoint)
open HeadGermNodes (headGrid headCount remainderBody remainder_body_at headNegWeight headArgument)
open HeadGermCentre (half_centre_bound)
open HeadCapRange (headCap subst_headCap head_node_range head_remainder_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Reading a program at a datum is the instance of the program. -/
theorem scalar_at_inst (f : PTm 1) (x : PTm n) : scalarAt f x = inst1 f x := by
  simp only [scalarAt, inst1, show (fun _ => x : Fin 1 → PTm n) = ![x] from
    funext fun i => (Matrix.cons_val_fin_one x ![] i).symm]

/-! ### The kernel grid of the head at a stage datum -/

/-- The denominator of the kernel grid of the head at `(t,x)` is `b`: the anchor exponent is `0`. -/
theorem head_stage_den (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n) :
    Γ ⊢[PRAAx] nodeDen (anchoredStage (headGrid g s₀ c T P) zero) (pairT t x) ≐ nodeDen g x := by
  have h := node_den_stage (Γ := Γ) (anchorGrid (headGrid g s₀ c T P) zero) t x
  rw [anchor_den_at, show scalarAt (zero : PTm 1) x = zero from PTm.subst_zero _] at h
  exact h.eqTrans (congrAp2 powF (add_zero (scalarAt g.gridClock x)) (.eqRefl two))

/-- The nodes of the kernel grid of the head at `(t,x)` are the nodes of the head grid. -/
theorem head_stage_node (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i t x : PTm n) :
    Γ ⊢[PRAAx] nodeNum (anchoredStage (headGrid g s₀ c T P) zero) i (pairT t x) ≐
      nodeNum (headGrid g s₀ c T P) i x := by
  have room : Γ ⊢[PRAAx] le
      (pw two (scalarAt (headGrid g s₀ c T P).gridClock x+scalarAt (zero : PTm 1) x))
      (scalarAt (headGrid g s₀ c T P).offset x+pw two (scalarAt (headGrid g s₀ c T P).gridClock x)) := by
    show Γ ⊢[PRAAx] le (pw two (scalarAt g.gridClock x+scalarAt (zero : PTm 1) x))
      (scalarAt (zero : PTm 1) x+pw two (scalarAt g.gridClock x))
    rw [show scalarAt (zero : PTm 1) x = zero from PTm.subst_zero _]
    exact le_congr (congrAp2 powF (add_zero (scalarAt g.gridClock x)).eqSymm (.eqRefl two))
      (zero_add _).eqSymm (le_refl _)
  rw [stage_node_num]
  exact (node_num_congr _ i (snd_pair t x)).eqTrans
    (anchor_node_num (Γ := Γ) (headGrid g s₀ c T P) zero i x room)

/-! ### One node -/

/-- **The argument of a node of the head**: `|am_i(t,x)| ≤ u·(r + 1)`. -/
theorem head_argument_cap (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i t x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (headCount g s₀) x)) :
    Γ ⊢[PRAAx] bounded (inst2 (headArgument g s₀ c T P) i (pairT t x))
      (scalarAt g.shiftNumerator x*succ (scalarAt (nodeExp g s₀) x)) one := by
  rw [argument_body_at]
  have hv' : Γ ⊢[PRAAx] le one
      (scalarAt (anchoredStage (headGrid g s₀ c T P) zero).shiftDenominator (pairT t x)) :=
    le_congr (.eqRefl _) (at_stage g.shiftDenominator t x).eqSymm hv
  have hL : Γ ⊢[PRAAx] le (nodeNum (anchoredStage (headGrid g s₀ c T P) zero) i (pairT t x))
      (pw two (succ (scalarAt (nodeExp g s₀) x))*
        nodeDen (anchoredStage (headGrid g s₀ c T P) zero) (pairT t x)) :=
    le_congr (head_stage_node g s₀ c T P i t x).eqSymm
      (congrMul (.eqRefl _) (head_stage_den g s₀ c T P t x).eqSymm) (head_node_range g s₀ c T P i x hi)
  exact bound_congr (.eqRefl _) (congrMul (at_stage g.shiftNumerator t x) (.eqRefl _)) (.eqRefl _)
    (argument_cap (anchoredStage (headGrid g s₀ c T P) zero) i (pairT t x)
      (succ (scalarAt (nodeExp g s₀) x)) hv' hL)

/-- **The weight of a node of the negative half of the head**: `|wm_i(t,x)| ≤ Cm·K/b` when the
kernel of the node is at most `K`. -/
theorem head_weight_cap (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i t x K : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hExt : Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x))
    (hi : Γ ⊢[PRAAx] lt i (scalarAt (headCount g s₀) x))
    (hk : Γ ⊢[PRAAx] bounded (kernel (anchoredStage (headGrid g s₀ c T P) zero) i (pairT t x)) K one) :
    Γ ⊢[PRAAx] bounded (inst2 (headNegWeight g s₀ c T P) i (pairT t x)) (headCap g s₀ x*K)
      (nodeDen g x) := by
  have hρ : Γ ⊢[PRAAx] bounded
      (inst2 (remainderBody (headGrid g s₀ c T P) s₀) i (sndT (pairT t x)))
      (nodeNum (stageGrid (headGrid g s₀ c T P)) i (pairT t x)*headCap g s₀ x)
      (nodeDen (stageGrid (headGrid g s₀ c T P)) (pairT t x)) := by
    have h := head_remainder_cap g s₀ c T P i x srcF clock hExt hi
    rw [← remainder_body_at] at h
    have e := snd_pair (Γ := Γ) t x
    rw [stage_node_num, stage_node_den]
    exact bound_congr (congrInst2 _ (.eqRefl i) e).eqSymm
      (congrMul (node_num_congr _ i e).eqSymm (.eqRefl _)) (node_den_congr _ e).eqSymm h
  exact bound_congr (.eqRefl _) (.eqRefl _)
    ((Common.mul_one_right _).eqTrans (node_den_stage (headGrid g s₀ c T P) t x))
    (rho_weight_decay (remainderBody (headGrid g s₀ c T P) s₀) (headGrid g s₀ c T P) zero i
      (pairT t x) (headCap g s₀ x) K one hρ (le_refl one) hk)

/-! ### The rows -/

/-- **The rows of the weights of the negative half of the head** (`rowsW`):
`|wm_i(t,x)| ≤ Cm·K/b` on the node range `i < b·L`, from the kernel cap `K` on that range. -/
theorem head_neg_rows (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x K : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hExt : Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x))
    (kcap : Γ ⊢[PRAAx] kernelCap (anchoredStage (headGrid g s₀ c T P) zero)
      (inst1 (headCount g s₀) x) (pairT t x) K) :
    Γ ⊢[PRAAx] summandsBounded (headNegWeight g s₀ c T P) (inst1 (headCount g s₀) x) (pairT t x)
      (headCap g s₀ x*K) (nodeDen g x) := by
  rw [← scalar_at_inst] at kcap ⊢
  unfold summandsBounded
  ipra_enter [hi] with [srcF, clock, hExt, kcap]
    using [subst_source, subst_scalarAt, subst_termsBounded, subst_pairT]
  simpa [Syn.shift, subst_scalarAt, subst_headCap, nodeDen, subst_unit, subst_pairT] using
    head_weight_cap g s₀ c T P (var 0) (Syn.shift t) (Syn.shift x) (Syn.shift K) srcF clock hExt hi
      (by rw [← kernel_body_at]; exact term_bound_at _ _ _ _ _ (var 0) kcap hi)

/-- **The rows of the arguments of the head** (`rowsA`): `|am_i(t,x)| ≤ u·(r + 1)` on the node range
`i < b·L`. -/
theorem head_arg_rows (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] summandsBounded (headArgument g s₀ c T P) (inst1 (headCount g s₀) x) (pairT t x)
      (scalarAt g.shiftNumerator x*succ (scalarAt (nodeExp g s₀) x)) one := by
  rw [← scalar_at_inst]
  unfold summandsBounded
  ipra_enter [hi] with [hv] using [subst_scalarAt, subst_pairT]
  simpa [Syn.shift, subst_scalarAt, subst_pairT] using
    head_argument_cap g s₀ c T P (var 0) (Syn.shift t) (Syn.shift x) hv hi

/-! ### The kernel cap from the kernel guard -/

/-- **The kernel cap of the head from the kernel guard**: `|κ_i(t,x)| ≤ 4` on the node range of the
head when `powerCost(a_i, b, J_t, 2W) ≤ 2^q` there. -/
theorem head_kernel_cap (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (guard : Γ ⊢[PRAAx] kernelGuard (anchoredStage (headGrid g s₀ c T P) zero)
      (inst1 (headCount g s₀) x) (pairT t x)) :
    Γ ⊢[PRAAx] kernelCap (anchoredStage (headGrid g s₀ c T P) zero) (inst1 (headCount g s₀) x)
      (pairT t x) (two*two) :=
  window_cap _ _ _
    (le_congr (.eqRefl one) (kernel_denominator_at (anchorGrid (headGrid g s₀ c T P) zero) t x).eqSymm
      (Common.one_le_mul _ _ hw (Common.one_le_mul _ _ Common.one_le_two hv)))
    guard

/-- **`rowsW` from the kernel guard**: `Wn = Cm·4`, `Wd = b`. -/
theorem head_neg_rows_guarded (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (t x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hExt : Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (guard : Γ ⊢[PRAAx] kernelGuard (anchoredStage (headGrid g s₀ c T P) zero)
      (inst1 (headCount g s₀) x) (pairT t x)) :
    Γ ⊢[PRAAx] summandsBounded (headNegWeight g s₀ c T P) (inst1 (headCount g s₀) x) (pairT t x)
      (headCap g s₀ x*(two*two)) (nodeDen g x) :=
  head_neg_rows g s₀ c T P t x (two*two) srcF clock hExt (head_kernel_cap g s₀ c T P t x hw hv guard)

/-! ### The negative half at the centre -/

/-- **The value at the centre of the negative half of the head**: `|Hm_t(0)| ≤ b·L·(Cm·K)/b` at
every degree `d` and every stage `t`. -/
theorem head_neg_centre_bound (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (d t x K : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hExt : Γ ⊢[PRAAx] le (succ (scalarAt (blockFloor g s₀) x)) (scalarAt s₀.externalCutoff x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (kcap : Γ ⊢[PRAAx] kernelCap (anchoredStage (headGrid g s₀ c T P) zero)
      (inst1 (headCount g s₀) x) (pairT t x) K) :
    Γ ⊢[PRAAx] bounded
      (evaluate (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) d
        (inst1 (headCount g s₀) x) (pairT t x)) centrePoint)
      (inst1 (headCount g s₀) x*(headCap g s₀ x*K)) (nodeDen g x) :=
  half_centre_bound (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (inst1 (headCount g s₀) x) d
    (pairT t x) _ _ _ (unit_positive _) (head_neg_rows g s₀ c T P t x K srcF clock hExt kcap)
    (head_arg_rows g s₀ c T P t x hv)

#print axioms head_stage_den
#print axioms head_stage_node
#print axioms head_argument_cap
#print axioms head_weight_cap
#print axioms head_neg_rows
#print axioms head_arg_rows
#print axioms head_kernel_cap
#print axioms head_neg_rows_guarded
#print axioms head_neg_centre_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapRows
