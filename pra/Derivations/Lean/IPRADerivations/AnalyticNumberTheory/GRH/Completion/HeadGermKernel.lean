import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringCoefficients

/-!
# The kernel recentring of a nonnegative quadrature over a fixed node range

`HeadGermStage.halfSide` asks, for each half of the head, the kernel recentring
`ChartRecentringHead.kernelRecentring w a N d d' y y' K` between the stage data `y = (t,x)` and
`y' = (t+1,x)`. The tree derives it for the windows of the continuation through three generic
steps, none of which reads how the node range depends on the stage. Composed for an arbitrary node
range `M`:

* `kernel_recentring_of_exp`: **`kernelRecentring … K` from the per-node kernel comparison**
  `NodeArgumentsReduction.nodeKernelExp w a M (d+1) y y' (s+1)`,
  `s = (K + 3) + (d' + 1) + L`:

      `|w_i(y') − w_i(y)·E_{d+1}(a_i(y)/2)| ≤ w_i(y)/2^(s+1)`   for every node `i < M`,

  together with: nonnegative weights and arguments at `y`, equal arguments at `y` and `y'`
  (`argumentsAgree`), the moment caps `c_j(M,y) ≤ 2^L` for `j ≤ d'` (`momentCaps`), `|a_i/2| ≤ R`,
  `1 ≤ R`, and the degree gap `16R + s + 1 + d' ≤ d + 1`
  (`NodeArgumentsReduction.recentring_of_exp`, `KernelNodesReduction.coefficients_of_nodes`,
  `ChartRecentringCoefficients.kernel_of_coefficients`);
* `rho_kernel_recentring`: the same for the weights `NodeJoinWeight.rhoWeight ρ G r` and the
  arguments of `anchoredStage G r` (the form of the two halves of the head, `HeadGermNodes`, with
  `r = 0`): the kernel comparison is `NodeJoinWeight.rho_stage_kernel_exp`, from the nonnegativity of
  `ρ`, the non-saturation of the kernel exponent and the comparison `KernelExpWeights.windowShift`
  of the kernel samples of the stages `t+1` and `t` at the nodes; the arguments agree by
  `KernelNodesStage.stage_arguments_agree`.

Signs: every step uses that the weights are nonnegative reals (the comparisons are relative errors
against the weight) and that the arguments are (the moments are monotone). This is why the signed
head is split into two nonnegative halves with arguments measured from the first node.

Not proved here (the hypotheses of `rho_kernel_recentring`): `hρ`, `hv`; `caps`; `hR`, `hR1`; `gap`;
`sat`; `shift`. In the tree `windowShift` follows from `KernelExpLog.window_shift_of_log` (a log
guard and the log comparison at the nodes); for the node range of the head these are not derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positiveTerms)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody)
open SignedGammaWindowSelection.Grid (scalarAt)
open NodeArgumentsHarmonic (halfBounded)
open NodeArgumentsReduction (nodeKernelExp recentring_of_exp)
open KernelNodesReduction (argumentsAgree momentCaps coefficients_of_nodes)
open KernelNodesStage (stage_arguments_agree)
open KernelExpWeights (windowShift)
open SlackScheduleStage (kernelUnsaturated)
open ChartRecentringCoefficients (kernel_of_coefficients)
open ChartRecentringHead (kernelRecentring)
open AnchoredChainGrid (anchorGrid anchoredStage)
open NodeJoinWeight (rhoWeight rho_positive rho_stage_kernel_exp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The kernel recentring at the precision `K` from the per-node kernel comparison.** -/
theorem kernel_recentring_of_exp (weight argument : PTm 2) (M d d' y y' K L R : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight M y) (ha : Γ ⊢[PRAAx] positiveTerms argument M y)
    (agree : Γ ⊢[PRAAx] argumentsAgree argument M y y')
    (caps : Γ ⊢[PRAAx] momentCaps weight argument M d' y L)
    (hR : Γ ⊢[PRAAx] halfBounded argument M y R) (hR1 : Γ ⊢[PRAAx] le one R)
    (gap : Γ ⊢[PRAAx] le (num 16*R+(succ (K+two)+succ d'+L)+one+d') (succ d))
    (exp : Γ ⊢[PRAAx] nodeKernelExp weight argument M (succ d) y y' (succ (succ (K+two)+succ d'+L))) :
    Γ ⊢[PRAAx] kernelRecentring weight argument M d d' y y' K :=
  kernel_of_coefficients weight argument M d d' y y' K
    (coefficients_of_nodes weight argument M d d' y y' (succ (K+two)+succ d') L hw ha agree caps
      (recentring_of_exp weight argument M d d' y y' (succ (K+two)+succ d'+L) R hw ha hR hR1 gap exp))

/-- **The kernel recentring of the quadrature with the weights `rhoWeight ρ G r`** over the node
range `M`, between the stages `t` and `t+1`, from the comparison of the kernel samples at the
nodes. -/
theorem rho_kernel_recentring (ρ : PTm 2) (G : Grid) (r : PTm 1) (M t x d d' K L R : PTm n)
    (hρ : Γ ⊢[PRAAx] positiveTerms ρ M x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt G.shiftDenominator x))
    (caps : Γ ⊢[PRAAx] momentCaps (rhoWeight ρ G r) (argumentBody (anchoredStage G r)) M d' (pairT t x) L)
    (hR : Γ ⊢[PRAAx] halfBounded (argumentBody (anchoredStage G r)) M (pairT t x) R)
    (hR1 : Γ ⊢[PRAAx] le one R)
    (gap : Γ ⊢[PRAAx] le (num 16*R+(succ (K+two)+succ d'+L)+one+d') (succ d))
    (sat : Γ ⊢[PRAAx] kernelUnsaturated (anchorGrid G r) t x)
    (shift : Γ ⊢[PRAAx] windowShift (anchorGrid G r) M t (succ d) (succ (succ (K+two)+succ d'+L)) x) :
    Γ ⊢[PRAAx] kernelRecentring (rhoWeight ρ G r) (argumentBody (anchoredStage G r)) M d d'
      (pairT t x) (pairT (succ t) x) K :=
  let pos := rho_positive ρ G r M t x hρ hv
  kernel_recentring_of_exp _ _ M d d' _ _ K L R pos.andE₁ pos.andE₂
    (stage_arguments_agree (anchorGrid G r) M t x) caps hR hR1 gap
    (rho_stage_kernel_exp ρ G r M t (succ d) _ x hρ sat shift)

#print axioms kernel_recentring_of_exp
#print axioms rho_kernel_recentring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermKernel
