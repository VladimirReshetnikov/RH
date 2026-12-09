import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelCapSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperJoin

/-!
# The kernel cap on a window and on the anchored stage zero of the joined grid

Notation of `PrimeRemainderDyadicLaplaceQuadrature`: the kernel of the grid `g` at the node `i`
and the datum `x` is the representative sample `κ_i = sample_rep(q, a_i, b, J, W)` with the clock
`q = kernelClock(x)`, the node `a_i = b + o + i` over the dyadic denominator `b`, and the exponent
`J/W` (kernel numerator and denominator). Every node lies above `b`, so the target `(b/a_i)^J` is
at most `1`.

The **cost** of the node is `powerCost(a_i, b, J, 2W)` (`nodeCost`), the rate of
`sample_power_error` for the plain sample of the half exponent; the **kernel guard** on the window
`M` (`kernelGuard g M x`) is `cost_i ≤ 2^q` for every `i < M`.

Proved here, as object derivations for free terms:

* `node_cap`: `|κ_i| ≤ 4` from `W ≥ 1` and `cost_i ≤ 2^q` (`KernelCapSample.sample_cap`);
* `window_cap`: the kernel cap `kernelCap g M x 4` (`|κ_i| ≤ 4` for every `i < M`) from `W ≥ 1` and
  the kernel guard;
* `stage_kernel_den`: on the anchored stage zero `joinStage g s₀ c T P` at `(0, x)` the kernel
  denominator `w · 2v` is positive when `w = kernelDenominator(g)(x) ≥ 1` and
  `v = shiftDenominator(g)(x) ≥ 1`;
* `kernel_cap`: **the kernel cap of the anchored stage zero**:
  `kernelCap (joinStage g s₀ c T P) N₀ (0, x) 4` on its window `N₀ = stageWindow g s₀ c T P x`,
  from `w ≥ 1`, `v ≥ 1` and the kernel guard of the stage on `N₀`.

Not proved here: the kernel guard is an explicit hypothesis of `window_cap` and `kernel_cap`
(it is paid by a raised kernel clock in `KernelCapPaid`); `w ≥ 1` and `v ≥ 1` are explicit
hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open GaussianScalarExponentialProductTail (termsBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen kernel)
open PrimeRemainderPositiveLaplaceRationalExponential (powerCost)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (kernel_denominator_at)
open OneBlockJoin (joinStage joinAnchored)
open JoinNoGoMass (kernelBody kernel_body_at)
open DensityUpperMass (kernelCap)
open DensityUpperJoin (stageWindow)
open KernelCapSample (sample_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst PrimeRemainderPositiveLaplaceRationalExponential.powerCost

/-- The cost `powerCost(a_i, b, J, 2W)` of the node `i`. -/
def nodeCost (g : Grid) (i x : PTm n) : PTm n :=
  powerCost (nodeNum g i x) (nodeDen g x) (scalarAt g.kernelNumerator x) (two*scalarAt g.kernelDenominator x)
ipra_subst nodeCost [nodeNum, nodeDen, subst_powerCost, subst_scalarAt]

/-- **The kernel guard** on the window `M`: `cost_i ≤ 2^q` for every `i < M`. -/
def kernelGuard (g : Grid) (M x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    le (nodeCost g (var 0) (Syn.shift x)) (unit (scalarAt g.kernelClock (Syn.shift x))))

/-- **One node**: `|κ_i| ≤ 4`. -/
theorem node_cap (g : Grid) (i x : PTm n) (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (guard : Γ ⊢[PRAAx] le (nodeCost g i x) (unit (scalarAt g.kernelClock x))) :
    Γ ⊢[PRAAx] bounded (kernel g i x) (two*two) one :=
  sample_cap (scalarAt g.kernelClock x) (nodeNum g i x) (nodeDen g x) (scalarAt g.kernelNumerator x)
    (scalarAt g.kernelDenominator x) (le_trans (unit_positive _) (le_add_right _ _)) (unit_positive _)
    (le_add_right _ _) hw guard

/-- **The window**: `kernelCap g M x 4`. -/
theorem window_cap (g : Grid) (M x : PTm n) (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (guard : Γ ⊢[PRAAx] kernelGuard g M x) : Γ ⊢[PRAAx] kernelCap g M x (two*two) := by
  show Γ ⊢[PRAAx] termsBounded (kernelBody g) M x (two*two) one
  unfold termsBounded
  refine .allI (.impI ?_)
  have hw' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g.kernelDenominator (Syn.shift x)) := by
    simpa only [Fm.shift, subst_le, subst_scalarAt, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.shift] using hw.shift
  have hg : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (nodeCost g (var 0) (Syn.shift x)) (unit (scalarAt g.kernelClock (Syn.shift x))) :=
    guard.allOpen.wk.impE Prf.hyp0
  have h := node_cap g (var 0) (Syn.shift x) hw'.wk hg
  rw [kernel_body_at]
  have e : (Syn.shift (two*two : PTm n) : PTm (n+1)) = two*two := by simp [Syn.shift]
  have e1 : (Syn.shift (one : PTm n) : PTm (n+1)) = one := by simp [Syn.shift]
  rw [e, e1]
  exact h

/-! ### The anchored stage zero of the joined grid -/

/-- The kernel denominator `w · 2v` of the anchored stage zero is positive. -/
theorem stage_kernel_den (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] le one (scalarAt (joinStage g s₀ c T P).kernelDenominator (pairT zero x)) := by
  have hw' : Γ ⊢[PRAAx] le one (scalarAt (joinAnchored g s₀ c T P).kernelDenominator x) := hw
  have hv' : Γ ⊢[PRAAx] le one (scalarAt (joinAnchored g s₀ c T P).shiftDenominator x) := hv
  exact le_congr (.eqRefl one) (kernel_denominator_at (joinAnchored g s₀ c T P) zero x).eqSymm
    (Common.one_le_mul _ _ hw' (Common.one_le_mul _ _ Common.one_le_two hv'))

/-- **The kernel cap of the anchored stage zero**: `|κ_i| ≤ 4` for every node `i < N₀` of the
window of the stage zero, under the kernel guard. -/
theorem kernel_cap (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (guard : Γ ⊢[PRAAx] kernelGuard (joinStage g s₀ c T P) (stageWindow g s₀ c T P x) (pairT zero x)) :
    Γ ⊢[PRAAx] kernelCap (joinStage g s₀ c T P) (stageWindow g s₀ c T P x) (pairT zero x) (two*two) :=
  window_cap _ _ _ (stage_kernel_den g s₀ c T P x hw hv) guard

#print axioms node_cap
#print axioms window_cap
#print axioms stage_kernel_den
#print axioms kernel_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelCapWindow
