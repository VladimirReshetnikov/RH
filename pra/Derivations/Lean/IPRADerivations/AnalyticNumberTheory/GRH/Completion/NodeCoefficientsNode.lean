import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeCoefficientsPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeNodeSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceWindow

/-!
# The prime part of the continuation's density at a node against one fixed source

Notation of `NodeSourceDensity`, `NodeSourceWindow`, `WindowBridgeNodeSource`: a grid `g` at the datum
`x` (dyadic denominator `b = 2^v`, nodes `a_i = b + o + i`, cutoffs `k_i = ⌊a_i/b⌋ + 1`), a
configuration `s₀`, and the node source `σ_i = nodeSource g s₀ = movingSource (liftInputs s₀)
(lift (j + 1))` read at `X_i = (k_i, x)`. By `WindowBridgeNodeSource.node_source_bridge` the prime part
of the continuation's density at node `i` is `normalizedPrefix σ_i a_i b k_i X_i`. Its fields at
`X_i`: twist `d(x)`, modulus `q(x)` (those of `s₀` at the datum), cutoff `k_i`, mesh
`M_i = 4·2^{p_i}` with `p_i = nodeLog(X_i)` the log clock of the configuration of `k_i`, and horizon
factorial `F_i = H_i!`.

A fixed source `τ` read at an input `Y` (for instance `WideRightConcrete.wideSource`: mesh
`M' = 4·2^{widePoint}`, horizon `M'·2^{4N}`, cutoff `N`) is compared with `σ_i`.

## Result

* `node_prime_part_close`: if `τ` has the twist and modulus of `s₀` (`hd`, `hq`), mesh `M' ≥ 1`, and
  cutoff `N ≥ k_i` (`cap`), then at node `i`

      |normalizedPrefix σ_i a_i b k_i X_i − normalizedPrefix τ a_i b k_i Y| ≤ W_i / B_i,
      W_i = 2·N!·E_i·hingeMass a_i b k_i (k_i!),
      B_i = M_i M' k_i! F_i N! F' a_i b,
      E_i = meshError M_i M' F_i F' k_i,

  i.e., with `y_i = a_i/b` and `h(y) = Σ_{1 ≤ j ≤ y} (1/j)(1 − j/y) ≤ 1 + log y`:

      |Δ_i| ≤ (2/b)·h(y_i)·(1/M_i + 1/M' + (k_i + 1)(M_i/F_i + M'/F')).

* `node_mesh_floor`: `M_i ≥ 4·2^{logMin(s₀)(x)}` at every node, so the mesh term `1/M_i` is at most
  `2^{-logMin(x)-2}` uniformly in the window.

## How the error depends on `k_i`

`k_i` enters (i) linearly through `meshError` (the factor `k_i + 1` in front of the horizon terms,
from moving the weights of primes `p ≤ k_i` to a common factorial), (ii) through `h(y_i)`, and (iii)
through `M_i` and `F_i`, which are programs of `k_i` via the scale `2^{⌊blog k_i/(62501 + 214(j+1))⌋}`
of the configuration `atNear (liftInputs s₀) k_i`. The only proved property of (iii) is the floor
`M_i ≥ 4·2^{logMin(x)}` (`node_mesh_floor`); neither monotonicity of `p_i` in `k_i` nor a lower bound
`F_i ≥ M_i·(k_i + 1)·T` is proved here. The fixed source's own mesh term `1/M'` does not depend on
`k_i` at all.

Not proved here: the hypotheses `hd`, `hq`, `hM'`, `cap` on the fixed source; any bound on the
horizon terms `(k_i + 1)·M_i/F_i`, `(k_i + 1)·M'/F'`; the centres.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinPrimeRows (normalizedPrefix)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingSource)
open NearRowsBlockGrid (blockOrder lift liftInputs cutoff_coordinate_at)
open NodeSourceDensity (nodeLog nodeInput node_mesh log_floor)
open NodeCoefficientsMesh (meshError)
open NodeCoefficientsPrefix (errorScale hingeMass prefix_close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The source read by the continuation's density at the nodes of `g` (order `j + 1`). -/
abbrev nodeSource (g : Grid) (s₀ : Inputs) : SmoothingData :=
  movingSource (liftInputs s₀) (lift (blockOrder g))

/-- **The node mesh is at least the mesh of the log floor**: `M_i ≥ 4·2^{logMin(s₀)(x)}`. -/
theorem node_mesh_floor (g : Grid) (s₀ : Inputs) (i x : PTm n) :
    Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (scalarAt s₀.logMin x))
      (scalarAt (nodeSource g s₀).mesh (nodeInput g i x)) := by
  let k := integerCutoff g i x
  have floor : Γ ⊢[PRAAx] le (scalarAt s₀.logMin x)
      (scalarAt (nodeLog (liftInputs s₀) (lift (blockOrder g))) (pairT k x)) :=
    le_congr (at_cutoff_field s₀.logMin k x) (.eqRefl _)
      (log_floor (liftInputs s₀) (lift (blockOrder g)) (pairT k x))
  exact le_congr (.eqRefl _) (node_mesh (liftInputs s₀) (lift (blockOrder g)) (pairT k x)).eqSymm
    (mul_le_mul_left (num 4) (GaussianFactorBudget.power_monotone_length two _ _ (le_succ_self one) floor))

/-- **The prime part at a node against a fixed source.** -/
theorem node_prime_part_close (g : Grid) (s₀ : Inputs) (τ : SmoothingData) (i x Y : PTm n)
    (hd : Γ ⊢[PRAAx] scalarAt τ.twist Y ≐ scalarAt s₀.twist x)
    (hq : Γ ⊢[PRAAx] scalarAt τ.modulus Y ≐ scalarAt s₀.leftModulus x)
    (hM' : Γ ⊢[PRAAx] le one (scalarAt τ.mesh Y))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt τ.cutoff Y)) :
    let σ := nodeSource g s₀
    let X := nodeInput g i x
    let k := integerCutoff g i x
    let a := nodeNum g i x
    let b := nodeDen g x
    Γ ⊢[PRAAx] distanceBounded (normalizedPrefix σ a b k X) (normalizedPrefix τ a b k Y)
      (errorScale σ τ X Y k * hingeMass a b k (fact k))
      (scalarAt σ.mesh X * scalarAt τ.mesh Y * fact k * fact (scalarAt σ.horizon X) *
        fact (scalarAt τ.cutoff Y) * fact (scalarAt τ.horizon Y) * a * b) := by
  intro σ X k a b
  have hb : Γ ⊢[PRAAx] le one b := unit_positive (scalarAt g.gridClock x)
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb (le_add_right _ _)
  have tw : Γ ⊢[PRAAx] scalarAt σ.twist X ≐ scalarAt τ.twist Y := (at_cutoff_field s₀.twist k x).eqTrans hd.eqSymm
  have md : Γ ⊢[PRAAx] scalarAt σ.modulus X ≐ scalarAt τ.modulus Y :=
    (at_cutoff_field s₀.leftModulus k x).eqTrans hq.eqSymm
  have hM : Γ ⊢[PRAAx] le one (scalarAt σ.mesh X) :=
    le_trans (GammaEulerConstantName.mesh_positive _) (node_mesh_floor g s₀ i x)
  have cut : Γ ⊢[PRAAx] scalarAt σ.cutoff X ≐ k := cutoff_coordinate_at k x
  have hK : Γ ⊢[PRAAx] le k (scalarAt σ.cutoff X) := le_congr (.eqRefl k) cut.eqSymm (le_refl k)
  have close := prefix_close σ τ X Y a b k tw md hM hM' hK cap ha hb
  have eK : Γ ⊢[PRAAx] fact (scalarAt σ.cutoff X) ≐ fact k := congrAp2 factF cut (.eqRefl zero)
  have eH : Γ ⊢[PRAAx] hingeMass a b k (fact (scalarAt σ.cutoff X)) ≐ hingeMass a b k (fact k) :=
    congrAp2 (sumF _) (.eqRefl _) (congrPairT (.eqRefl _) eK)
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) eH)
    (congrMul (congrMul (congrMul (congrMul (congrMul (congrMul (.eqRefl _) eK) (.eqRefl _)) (.eqRefl _))
      (.eqRefl _)) (.eqRefl _)) (.eqRefl _)) close

#print axioms node_mesh_floor
#print axioms node_prime_part_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeCoefficientsNode
