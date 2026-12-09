import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeDensityFixed
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The node density itself against the fixed density

Notation of `NodeDensityFixed`. The node bridge (`WindowBridgeNodeSource.node_source_bridge`) states
at node `i`, under per-node readiness `nodeReady g S t i x` and the moving near bound
`movingPower S t k_i x` (`S = liftInputs s₀`, `t = lift (j + 1)`),

    ρ_i·(1/a) + P_i + c₋/(b F_i) = Bar/(b D) + (L_i + φ(q)·c₊)/(b φ(q) F_i).

## Results (arbitrary terms, arbitrary context)

* `bridge_solve`: the field identity behind it: from `W + P + c₋/(bF) = Bar + (L + h c₊)/(bhF)` with
  `W = A·B` and `1 ≤ b, h, F`, `W = Bar − (P − (1/b)(c₊/F − c₋/F) − L/(bhF))`;
* `node_density_share`: **the node density is `Bar/(bD) − R_i`**:
  `ρ_i·(1/a) = qsub (barrierAt g i x) (nodeRemainder g s₀ i x)`;
* `node_density_bridge`: **the node density against the fixed density**,
  `|ρ_i·(1/a) − (Bar/(bD) − R')| ≤ 5·2^{-ρ}`, under the hypotheses of
  `NodeDensityFixed.node_density_fixed` and the two bridge inputs;
* `node_density_bridge_frozen`: the same for the frozen source of `s₀` (`frozenConfig s₀ n₀ t₀` read
  at `x`).

Not proved here: the bridge inputs `ready` and `near` are hypotheses (they are the inputs of
`NodeSourceDensity.node_density_positive`; `NodeSourceWindow` derives them on a window from the
clock floor, the source guards and the scalar inequality of the cofinal near bound).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedBridge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open PrimeRemainderCenterName (source)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingPower)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NodeSourceDensity (nodeDensity nodeReady)
open WindowBridgeNodeSource (node_source_bridge)
open NodeDensityFixed (nodeRemainder fixedRemainder barrierAt node_density_fixed)
open NodeDensityFixedSource (frozenConfig frozen_scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **Solving the node bridge for the density.** -/
theorem bridge_solve (A B P Bar cpos cneg L b h F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (bridge : Γ ⊢[PRAAx] qadd (qadd (qmul A B) P) (radiusPoint cneg (b*F)) ≐
      qadd Bar (radiusPoint (L+h*cpos) (b*h*F))) :
    Γ ⊢[PRAAx] qmul A B ≐
      qsub Bar (qsub (qsub P (qmul (radiusPoint one b) (qsub (radiusPoint cpos F) (radiusPoint cneg F))))
        (radiusPoint L (b*h*F))) := by
  have hbF : Γ ⊢[PRAAx] le one (b*F) := positive_product _ _ hb hF
  have hbhF : Γ ⊢[PRAAx] le one (b*h*F) := positive_product _ _ (positive_product _ _ hb hh) hF
  ipra_gauss_eq with [bridge, hb, hh, hF, hbF, hbhF] using [radiusPoint, radiusNumerator]

/-- **The node density is the barrier minus the node remainder**: `ρ_i·(1/a) = Bar/(bD) − R_i`. -/
theorem node_density_share (g : Grid) (s₀ : Inputs) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g (liftInputs s₀) (lift (blockOrder g)) i x)
    (near : Γ ⊢[PRAAx] movingPower (liftInputs s₀) (lift (blockOrder g)) (integerCutoff g i x) x) :
    Γ ⊢[PRAAx] qmul (nodeDensity g (liftInputs s₀) (lift (blockOrder g)) i x) (radiusPoint one (nodeNum g i x)) ≐
      qsub (barrierAt g i x) (nodeRemainder g s₀ i x) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive (scalarAt g.gridClock x)
  have hq := ready.andE₂.andE₁
  exact bridge_solve _ _ _ _ _ _ _ _ _ _ hb
    (CenteredGeometricPrimeModelGuard.totient_positive _ hq) (GammaEulerMesh.factorial_positive _)
    (node_source_bridge g (liftInputs s₀) (lift (blockOrder g)) i x ready near)

/-- **The node density against the fixed density**: `|ρ_i·(1/a) − (Bar/(bD) − R')| ≤ 5·2^{-ρ}`. -/
theorem node_density_bridge (g : Grid) (s₀ s₁ : Inputs) (N : PTm 1) (i x y ρ : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g (liftInputs s₀) (lift (blockOrder g)) i x)
    (near : Γ ⊢[PRAAx] movingPower (liftInputs s₀) (lift (blockOrder g)) (integerCutoff g i x) x)
    (hq : Γ ⊢[PRAAx] scalarAt s₁.leftModulus y ≐ scalarAt s₀.leftModulus x)
    (hd : Γ ⊢[PRAAx] scalarAt s₁.twist y ≐ scalarAt s₀.twist x)
    (hJ : Γ ⊢[PRAAx] scalarAt s₁.length y ≐ scalarAt s₀.length x)
    (ha₁ : Γ ⊢[PRAAx] le one (scalarAt s₁.geometry.scale y))
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt N y))
    (hv : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv₁ : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₁.logMin y))
    (hT : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₀.logMin x)))
    (hT₁ : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₁.logMin y)))
    (hH : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₀.harmonicMin x)))
    (hH₁ : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₁.harmonicMin y)))
    (hExt : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₀.externalCutoff x))
    (hExt₁ : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₁.externalCutoff y)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (nodeDensity g (liftInputs s₀) (lift (blockOrder g)) i x) (radiusPoint one (nodeNum g i x)))
      (qsub (barrierAt g i x) (fixedRemainder g s₁ N i x y)) (num 5) (unit ρ) :=
  distance_congr (node_density_share g s₀ i x ready near).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (node_density_fixed g s₀ s₁ N i x y ρ hq hd hJ ha₁ srcF cap hv hv₁ hT hT₁ hH hH₁ hExt hExt₁)

/-- **The node density against the frozen source of `s₀`** (`frozenConfig s₀ n₀ t₀` read at `x`). -/
theorem node_density_bridge_frozen (g : Grid) (s₀ : Inputs) (n₀ t₀ N : PTm 1) (i x ρ : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g (liftInputs s₀) (lift (blockOrder g)) i x)
    (near : Γ ⊢[PRAAx] movingPower (liftInputs s₀) (lift (blockOrder g)) (integerCutoff g i x) x)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (cap : Γ ⊢[PRAAx] le (integerCutoff g i x) (scalarAt N x))
    (hv : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hT : Γ ⊢[PRAAx] le (num 8*(succ (integerCutoff g i x)*unit ρ))
      (GammaEulerConstantName.mesh (scalarAt s₀.logMin x)))
    (hH : Γ ⊢[PRAAx] le (succ (integerCutoff g i x)*(num 8*(succ (integerCutoff g i x)*unit ρ)))
      (unit (scalarAt s₀.harmonicMin x)))
    (hExt : Γ ⊢[PRAAx] le (unit (unit ρ)) (scalarAt s₀.externalCutoff x)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (nodeDensity g (liftInputs s₀) (lift (blockOrder g)) i x) (radiusPoint one (nodeNum g i x)))
      (qsub (barrierAt g i x) (fixedRemainder g (frozenConfig s₀ n₀ t₀) N i x x)) (num 5) (unit ρ) :=
  node_density_bridge g s₀ (frozenConfig s₀ n₀ t₀) N i x x ρ ready near (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (frozen_scale_positive s₀ n₀ t₀ x) srcF cap hv hv hT hT hH hH hExt hExt

#print axioms bridge_solve
#print axioms node_density_share
#print axioms node_density_bridge
#print axioms node_density_bridge_frozen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeDensityFixedBridge
