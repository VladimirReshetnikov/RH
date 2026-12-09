import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeNode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeSourceDensity

/-!
# The node bridge for the node-source density of the continuation

Notation of `NodeSourceDensity`: for a grid `g`, a configuration `S` and an exponent program `t`, the
node-source density `nodeDensity g S t i x` reads at node `i` (node `a = b + o + i`, `b = 2^v`,
cutoff `k = ⌊a/b⌋ + 1`) the source `σ_i = movingSource S t` at the packed input `X_i = (k, x)`, with
its centres `c₋ = movingNeg S t (X_i)`, `c₊ = movingPos S t (X_i)`, its horizon factorial
`F_i = (horizon σ_i (X_i))!`, its modulus `q_i` and the mesh factor `m_i = 4·2^{p_i ∸ v}`
(`p_i = nodeLog S t (X_i)`). This is the density of the weights of the continuation
(`NodeJoinMass`, `NodeSourceWindow`).

## Result

* `node_source_bridge`: under per-node readiness `nodeReady g S t i x` and the cofinal near bound
  `movingPower S t k x` (the inputs of `NodeSourceDensity.node_density_positive`),

      ρ_i·(1/a) + normalizedPrefix σ_i a b k X_i + c₋/(b F_i)
        = Bar/(b D) + (fractionalLog a b m_i F_i + φ(q_i)·c₊)/(b φ(q_i) F_i).

  The prime part of the continuation's density at node `i` is the Mellin prime prefix of the
  node's own source `σ_i` at the real point `a/b`.

Not proved here: nothing beyond the displayed hypotheses. The sources `σ_i` of different nodes have
different meshes, horizons and centres (twist and modulus are those of `S` at `X_i`); the Mellin
prime quadrature of `PrimeRemainderMellinPrimeTranspose` reads ONE source. Bounding the difference
of the normalised coefficients of `σ_i` and of a fixed source, and of the centres, is not done here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeNodeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum integerCutoff)
open PrimeRemainderFractionalCenteredBound (fractionalDen fractionalPos fractionalNeg)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open PrimeRemainderMellinPrimeRows (normalizedPrefix)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPositiveLaplaceBarrier (barrier)
open PrimeRemainderPositiveLaplaceDensity (gap dyadic_density_from_near)
open NearRowsCofinal (movingSource movingNeg movingPos movingPower)
open NodeSourceDensity (nodeLog nodeInput nodeDensity nodeReady node_mesh node_near)
open NearRowsBlockGrid (cutoff_coordinate_at)
open SignedGammaWindowSelection.Grid (scalarAt)
open WindowBridgeNode (prime_share split_cleared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The node bridge for the node-source density.** -/
theorem node_source_bridge (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x)
    (near : Γ ⊢[PRAAx] movingPower S t (integerCutoff g i x) x) :
    let a := nodeNum g i x
    let b := nodeDen g x
    let X := nodeInput g i x
    let σ := movingSource S t
    let j := scalarAt g.nearOrder x
    let D := unit (scalarAt g.barrierClock x)
    let h := phi (scalarAt σ.modulus X)
    let F := fact (scalarAt σ.horizon X)
    let m := meshFactor (scalarAt (nodeLog S t) X) (scalarAt g.gridClock x)
    Γ ⊢[PRAAx] qadd
        (qadd (qmul (nodeDensity g S t i x) (radiusPoint one a))
          (normalizedPrefix σ a b (integerCutoff g i x) X))
        (radiusPoint (scalarAt (movingNeg S t) X) (b*F)) ≐
      qadd (radiusPoint (barrier a b j (succ (j+succ j)) D) (b*D))
        (radiusPoint (fractionalLog a b m F+h*scalarAt (movingPos S t) X) (b*h*F)) := by
  intro a b X σ j D h F m
  let v := scalarAt g.gridClock x
  let k := integerCutoff g i x
  let w := succ (j+succ j)
  let cneg := scalarAt (movingNeg S t) X
  let cpos := scalarAt (movingPos S t) X
  let P := fractionalPos σ a b k X cneg
  let N := fractionalNeg σ a b m X cpos
  let Q := fractionalDen σ a X
  let Xf := fact (scalarAt σ.cutoff X)
  let L := fractionalLog a b m F
  let Bar := barrier a b j w D
  let G := gap a b j w D P N Q
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have ha' : Γ ⊢[PRAAx] le (unit v) a := le_add_right _ _
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb ha'
  have hq : Γ ⊢[PRAAx] le one (scalarAt σ.modulus X) := ready.andE₂.andE₁
  have hh : Γ ⊢[PRAAx] le one h := totient_positive _ hq
  have hX : Γ ⊢[PRAAx] le one Xf := GammaEulerMesh.factorial_positive _
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hQ : Γ ⊢[PRAAx] le one Q :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hh ha) hX) hF
  have den := dyadic_density_from_near σ a v (scalarAt (nodeLog S t) X) j X cneg cpos D ha'
    ready.andE₁ hq hD (node_mesh S t X)
    (le_congr (.eqRefl k) (cutoff_coordinate_at k x).eqSymm (le_refl k))
    (node_near S t k x _ ready.andE₂.andE₂ near)
  have live : Γ ⊢[PRAAx] Q*Bar+D*N ≐ D*P+G := den.andE₁
  have split : Γ ⊢[PRAAx] qadd (qmul (radiusPoint (a*G) (b*D*Q)) (radiusPoint one a)) (radiusPoint P (b*Q)) ≐
      qadd (radiusPoint Bar (b*D)) (radiusPoint N (b*Q)) :=
    split_cleared a b D Q Bar N P G ha hb hD hQ live
  have prime : Γ ⊢[PRAAx] radiusPoint P (b*Q) ≐
      qadd (normalizedPrefix σ a b k X) (radiusPoint cneg (b*F)) :=
    prime_share σ a b k X cneg ha hb hq
  have hbhF : Γ ⊢[PRAAx] le one (b*h*F) := positive_product _ _ (positive_product _ _ hb hh) hF
  have haX : Γ ⊢[PRAAx] le one (a*Xf) := positive_product _ _ ha hX
  have nNum : Γ ⊢[PRAAx] a*Xf*(L+h*cpos) ≐ (L+h*cpos)*(a*Xf) := by ipra_ring
  have nDen : Γ ⊢[PRAAx] b*(h*a*Xf*F) ≐ (b*h*F)*(a*Xf) := by ipra_ring
  have logEq : Γ ⊢[PRAAx] radiusPoint (a*Xf*(L+h*cpos)) (b*(h*a*Xf*F)) ≐ radiusPoint (L+h*cpos) (b*h*F) :=
    (radius_congr nNum nDen).eqTrans (radius_rescale (L+h*cpos) (b*h*F) (a*Xf) hbhF haX)
  have window : Γ ⊢[PRAAx] qadd (qadd (qmul (nodeDensity g S t i x) (radiusPoint one a))
        (normalizedPrefix σ a b k X)) (radiusPoint cneg (b*F)) ≐
      qadd (qmul (radiusPoint (a*G) (b*D*Q)) (radiusPoint one a)) (radiusPoint P (b*Q)) :=
    (GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans (qadd_congr (.eqRefl _) prime.eqSymm)
  exact window.eqTrans (split.eqTrans (qadd_congr (.eqRefl _) logEq))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeNodeSource
