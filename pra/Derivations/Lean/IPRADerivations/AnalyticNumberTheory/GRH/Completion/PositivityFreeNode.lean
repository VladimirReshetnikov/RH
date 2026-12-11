import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinCap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PositivityFreeDensityPoint

/-!
# Positivity of the node-source density needs no near bound

Notation of `NodeSourceDensity`: `nodeDensity g S t i x` is the density at node `i` of the source
configured for the node's own cutoff `k_i`, read at `X_i = nodeInput g i x = (k_i, x)`;
`nodeReady g S t i x` is per-node readiness (`v ≤ p_i`, `1 ≤ q(X_i)`, `t(X_i) = j + 1`). Notation of
`NodeSourceWindow`, `NodeJoinCap`: `S = liftInputs s₀`, `t = lift (blockOrder g)`,
`nodeDensityBody g s₀`, `nodeWeights gd gk s₀`.

`NodeSourceDensity.node_density_positive` takes `nodeReady` and the cofinal near bound
`movingPower S t k_i x` and returns `positive ρ_i ⋏ canonical ρ_i`. It obtains them as the second
and third conjuncts of `PrimeRemainderPositiveLaplaceDensity.dyadic_density_from_near`, which
`density_readback` proves from the positivity of the denominator of the sample alone
(`PositivityFreeDensityPoint.density_point_positive`). The near bound, the clock comparison
`v ≤ p_i`, the mesh identity and the exponent identity serve only the first conjunct (the truncated
gap is the signed difference), which `node_density_positive` discards. Here the two conjuncts are
proved directly.

## Results (arbitrary terms, arbitrary context)

* `node_density_positive_modulus`: `positive ρ_i ⋏ canonical ρ_i` from `1 ≤ q(X_i)` alone (the
  second conjunct of `nodeReady`), for an arbitrary configuration `S` and exponent program `t`;
* `node_density_positive_free`: the same from `nodeReady g S t i x`, without the near bound
  (`NodeSourceDensity.node_density_positive` without `near`);
* `node_weight_positive_modulus`, `node_weight_positive_free`: the same for the node-source weight
  (`NodeSourceDensity.node_weight_positive` without `near`);
* `node_density_window_free`: **`positiveTerms (nodeDensityBody g s₀) N x` on every window `N` from
  `1 ≤ q(s₀)(x)` alone** (`ScalarElevenNode.node_density_window11` and
  `NodeJoinCap.node_density_window` without `srcG`, `floor`, `clock`, `unitAtNodes`, `scalar`; of
  `srcF` only its first conjunct is read);
* `node_positive_window_free`: positivity of the node-source weights and of the arguments of `gk` on
  every window from `1 ≤ q(s₀)(x)` and `1 ≤ v'(gk)(x)` (`ScalarElevenNode.node_positive_window11`,
  `NodeSourceWindow.node_positive_window` without the same five hypotheses).

Not proved here: nothing about the value of the density. Without the near bound at a node the
numerator of `ρ_i` contains the truncation of the barrier-minus-remainder difference, which is `0`
where the difference is negative; the identity `ρ_i·(1/a_i) = Bar_i/(bD) − R_i`
(`NodeDensityFixedBridge.node_density_share`, through `WindowBridgeNodeSource.node_source_bridge`)
still takes the near bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_multiply)
open GaussianRationalHorner (canonical)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum integerCutoff argumentBody argument_body_at)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (movingSource)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open AnchoredChainGrid (argument_positive_row)
open NodeSourceDensity (nodeDensity nodeInput nodeReady nodeWeight node_weight_body_at)
open NodeSourceWindow (nodeWeights)
open NodeJoinCap (nodeDensityBody node_density_body_at)
open PositivityFreeDensityPoint (dyadic_density_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One node -/

/-- **The node-source density is a nonnegative canonical fraction as soon as the modulus is positive
at the packed input of the node.** No near bound, no clock comparison and no exponent identity is
read. -/
theorem node_density_positive_modulus (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt S.leftModulus (nodeInput g i x))) :
    Γ ⊢[PRAAx] positive (nodeDensity g S t i x) ⋏ canonical (nodeDensity g S t i x) :=
  dyadic_density_positive (movingSource S t) (nodeNum g i x) (scalarAt g.gridClock x)
    (scalarAt g.nearOrder x) _ (nodeInput g i x) (unit (scalarAt g.barrierClock x)) _ _
    (le_add_right _ _) hq (unit_positive _)

/-- **Row-local positivity of the node-source density without the near bound**
(`NodeSourceDensity.node_density_positive` without `near`). -/
theorem node_density_positive_free (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x) :
    Γ ⊢[PRAAx] positive (nodeDensity g S t i x) ⋏ canonical (nodeDensity g S t i x) :=
  node_density_positive_modulus g S t i x ready.andE₂.andE₁

/-- The node-source weight is nonnegative as soon as the modulus is positive at the packed input of
the node. -/
theorem node_weight_positive_modulus (gd gk : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt S.leftModulus (nodeInput gd i x))) :
    Γ ⊢[PRAAx] positive (nodeWeight gd gk S t i x) :=
  positive_multiply _ _ (node_density_positive_modulus gd S t i x hq).andE₁
    (positive_multiply _ _
      (actual_positive_fraction one (nodeNum gd i x) (le_trans (unit_positive _) (le_add_right _ _)))
      (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive (scalarAt gk.kernelClock x)
        (nodeNum gk i x) (nodeDen gk x) (scalarAt gk.kernelNumerator x) (scalarAt gk.kernelDenominator x)))

/-- **Row-local positivity of the node-source weight without the near bound**
(`NodeSourceDensity.node_weight_positive` without `near`). -/
theorem node_weight_positive_free (gd gk : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady gd S t i x) :
    Γ ⊢[PRAAx] positive (nodeWeight gd gk S t i x) :=
  node_weight_positive_modulus gd gk S t i x ready.andE₂.andE₁

/-- The modulus of the lifted configuration at the packed input of a node is the modulus of the
configuration at the datum. -/
theorem node_modulus_at (g : Grid) (s₀ : Inputs) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x)) :
    Γ ⊢[PRAAx] le one (scalarAt (liftInputs s₀).leftModulus (nodeInput g i x)) :=
  le_congr (.eqRefl one) (at_cutoff_field s₀.leftModulus (integerCutoff g i x) x).eqSymm hq

/-! ### A window -/

/-- **Positivity of the node density on every window, from the positivity of the modulus of the
configuration alone.** No anchor floor, no clock floor, no source guard beyond `1 ≤ q`, and no
node-wise guard. -/
theorem node_density_window_free (g : Grid) (s₀ : Inputs) (N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x)) :
    Γ ⊢[PRAAx] positiveTerms (nodeDensityBody g s₀) N x := by
  unfold positiveTerms
  ipra_enter [hi] with [hq] using [subst_scalarAt]
  rw [node_density_body_at]
  exact (node_density_positive_modulus g _ _ (var 0) _ (node_modulus_at g s₀ (var 0) _ hq)).andE₁

/-- **Positivity of the node-source weights and of the arguments of `gk` on every window**, from
`1 ≤ q(s₀)(x)` and `1 ≤ v'(gk)(x)`. -/
theorem node_positive_window_free (gd gk : Grid) (s₀ : Inputs) (N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt s₀.leftModulus x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt gk.shiftDenominator x)) :
    Γ ⊢[PRAAx] positiveTerms (nodeWeights gd gk s₀) N x ⋏ positiveTerms (argumentBody gk) N x := by
  refine .andI ?_ ?_
  · unfold positiveTerms
    ipra_enter [hi] with [hq] using [subst_scalarAt]
    rw [node_weight_body_at]
    exact node_weight_positive_modulus gd gk _ _ (var 0) _ (node_modulus_at gd s₀ (var 0) _ hq)
  · unfold positiveTerms
    ipra_enter [hi] with [hv] using [subst_scalarAt]
    rw [argument_body_at]
    exact argument_positive_row gk (var 0) _ hv

#print axioms node_density_positive_modulus
#print axioms node_density_positive_free
#print axioms node_weight_positive_modulus
#print axioms node_weight_positive_free
#print axioms node_density_window_free
#print axioms node_positive_window_free

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityFreeNode
