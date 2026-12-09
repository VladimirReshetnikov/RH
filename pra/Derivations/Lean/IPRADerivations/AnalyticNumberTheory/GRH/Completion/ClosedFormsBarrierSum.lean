import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerSum
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# The Mellin-weighted barrier sum of a window against its closed form

Notation of `WindowBridgeSum`: a grid `g` at the datum `x` has the dyadic denominator
`b = 2^v` (`v` the grid clock), the offset `o`, the nodes `a_i = b + o + i` (the points
`y_i = a_i/b`), the first node `a₀ = b + o` (`start`), and at node `i` the barrier share
`Bar_i/(b·D)` (`barrierShare`, `Bar_i/D ≥ 2·y_i^{-θ}` the least such numerator over `D`,
`θ = j/w`). The Mellin multiplier is `μ_i = point(p, z/B + 1, a_i, b) ≈ y_i^{z/B}`
(`WindowBridgeSum.mellinPower`; with `z/B = −s` it is `y_i^{−s}`). For a second exponent `z'/B'`
the panel `panel(p', z', B', a, b) = (1/b)·point(p', z', B', a, b) ≈ (1/b)·(a/b)^{z'/B' − 1}`
(`PrimeRemainderMellinPowerCell.panel`), the quadrature `Q = Σ_{i<N} panel(p', z', B', a₀+i, b)`
and the endpoint primitive `primitiveDiff(p', z', B', a₀, b, N) =
(hi^{z'/B'} − lo^{z'/B'})/(z'/B')` with `lo = a₀/b`, `hi = (a₀+N)/b`
(`PrimeRemainderMellinPowerSum`).

With `z'/B' = z/B + 1 − θ` (i.e. `1 − s − θ`) the closed form `2·primitiveDiff` is
`2(hi^{1−θ−s} − lo^{1−θ−s})/(1−θ−s) = 2(lo^{1−θ−s} − hi^{1−θ−s})/(s+θ−1) = ∫_{lo}^{hi} 2y^{−θ}y^{−s} dy`.

## Results (arbitrary terms, arbitrary context)

* `barrierNodes g p z B p' z' B' N x A E` is the node comparison
  `|μ_i·Bar_i/(b·D) − 2·panel(p', z', B', a_i, b)| ≤ A/E` for every node `i < N`, written as a
  `termsDistance` of the two finite-sum bodies; `barrier_term_at` and `panel_term_at` read its
  two sides at a node.
* `barrier_closed_form`: from `barrierNodes`, `1 ≤ E`, and the inputs of
  `PrimeRemainderMellinPowerSum.dyadic_mellin_power` at the exponent `z'/B'` (separation
  `separated z' B'`, the compact exponent bound `R`, the horizon `a₀ + N ≤ T·b`, `R + 1 ≤ a₀`,
  the clock `2v ≤ p'`):

      |Σ_{i<N} μ_i·Bar_i/(b·D) − 2·primitiveDiff(p', z', B', a₀, b, N)|
          ≤ (N·A·b + 2·cost(R, B', T)·E)/(E·b).

Not proved here: the node comparison `barrierNodes` itself (the value comparison of `Bar_i/D`
with the power name at the exponent `−θ`, and the product of that name with `μ_i` as the power
name at `z'/B' − 1 = z/B − θ`); it is the hypothesis `nodes` of `barrier_closed_form`, discharged in
`ClosedFormsBarrierWindow.barrier_nodes` (from `ClosedFormsBarrierNode.node_share`). The other hypotheses (`sep`, `hc`, `ht`, `small`, `clock`, `hE`) are the
displayed checkable guards.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsBarrierSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum)
open PrimeRemainderMellinPowerCell (panel)
open PrimeRemainderMellinPowerSum (panelBody quadrature primitiveDiff cost dyadic_mellin_power)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeNode (barrierShare)
open WindowBridgeSum (times mellinBody mellinPower barrierBody times_at barrier_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first node `a₀ = b + o` of the window. -/
def start (g : Grid) (x : PTm n) : PTm n := nodeDen g x+scalarAt g.offset x

/-- The constant `2` as a Gaussian rational. -/
def twoPoint : PTm n := radiusPoint two one

/-- The Mellin-weighted barrier body `μ_i·Bar_i/(b·D)`. -/
def barrierTerm (g : Grid) (p z B : PTm 1) : PTm 2 := times (mellinBody g p z B) (barrierBody g)

/-- The doubled panel body, read at `pairT 2 (data p' z' B' a₀ b)`. -/
def doubledPanel : PTm 2 := GaussianRationalFiniteSum.multiplyBody panelBody

/-- The datum of the doubled panel body. -/
def panelDatum (g : Grid) (p' z' B' x : PTm n) : PTm n :=
  pairT twoPoint (PrimeRemainderMellinPowerSum.data p' z' B' (start g x) (nodeDen g x))

/-- **The node comparison**: `|μ_i·Bar_i/(b·D) − 2·panel(p', z', B', a_i, b)| ≤ A/E` for `i < N`. -/
def barrierNodes (g : Grid) (p z B : PTm 1) (p' z' B' N x A E : PTm n) : Fm PTm n :=
  termsDistance (barrierTerm g p z B) doubledPanel N x (panelDatum g p' z' B' x) A E

theorem mellin_body_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (mellinBody g p z B) i x = mellinPower g p z B i x := by
  simp [inst2,mellinBody,mellinPower,point,nodeNum,nodeDen,subst_scalarAt]

/-- The left side of the node comparison at a node. -/
theorem barrier_term_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (barrierTerm g p z B) i x = qmul (mellinPower g p z B i x) (barrierShare g i x) := by
  rw [barrierTerm,times_at,mellin_body_at,barrier_body_at]

theorem start_node (g : Grid) (i x : PTm n) : Γ ⊢[PRAAx] start g x+i ≐ nodeNum g i x := by
  unfold start nodeNum
  ipra_ring

/-- The right side of the node comparison at a node: `2·panel(p', z', B', a_i, b)`. -/
theorem panel_term_at (g : Grid) (p' z' B' i x : PTm n) :
    Γ ⊢[PRAAx] inst2 doubledPanel i (panelDatum g p' z' B' x) ≐
      qmul twoPoint (panel p' z' B' (nodeNum g i x) (nodeDen g x)) := by
  have read := (GaussianRationalFiniteSum.multiply_body_at (Γ := Γ) panelBody twoPoint i
    (PrimeRemainderMellinPowerSum.data p' z' B' (start g x) (nodeDen g x))).eqTrans
    (qmul_congr (.eqRefl _) (PrimeRemainderMellinPowerSum.panel_body_at p' z' B' (start g x) (nodeDen g x) i))
  have node : Γ ⊢[PRAAx] panel p' z' B' (start g x+i) (nodeDen g x) ≐
      panel p' z' B' (nodeNum g i x) (nodeDen g x) := by
    ipra_congr (panel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl p',.eqRefl z',.eqRefl B',start_node g i x,.eqRefl (nodeDen g x)]
      using [panel,point,GaussianDominantPairAlgebra.radiusPoint]
  exact read.eqTrans (qmul_congr (.eqRefl _) node)

/-- The doubled panels sum to twice the quadrature. -/
theorem doubled_sum (g : Grid) (p' z' B' N x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum doubledPanel N (panelDatum g p' z' B' x) ≐
      qmul twoPoint (quadrature p' z' B' (start g x) (nodeDen g x) N) :=
  GaussianRationalFiniteSum.sum_multiply panelBody twoPoint N _

/-- **The barrier sum against its closed form.** -/
theorem barrier_closed_form (g : Grid) (p z B : PTm 1) (p' z' B' R T A E N x : PTm n)
    (nodes : Γ ⊢[PRAAx] barrierNodes g p z B p' z' B' N x A E)
    (hE : Γ ⊢[PRAAx] le one E)
    (sep : Γ ⊢[PRAAx] separated z' B')
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z' B') R B' one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) p') :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (barrierTerm g p z B) N x)
      (qmul twoPoint (primitiveDiff p' z' B' (start g x) (nodeDen g x) N))
      (N*A*nodeDen g x+two*cost R B' T*E) (E*nodeDen g x) := by
  let v := scalarAt g.gridClock x
  let b := nodeDen g x
  let a := start g x
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hab : Γ ⊢[PRAAx] le (unit v) a := le_add_right _ _
  have summed := GaussianRationalRiemannRefinement.sum_distance _ _ N x (panelDatum g p' z' B' x) A E hE nodes
  have left : Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (barrierTerm g p z B) N x)
      (qmul twoPoint (quadrature p' z' B' a b N)) (N*A) E :=
    distance_congr (.eqRefl _) (doubled_sum g p' z' B' N x) (.eqRefl _) (.eqRefl _) summed
  have mellin := dyadic_mellin_power p' z' R B' T a v N sep hc hab ht small clock
  have flipped := distance_symmetric _ _ _ _ hb mellin
  have two_bound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (twoPoint : PTm n) two one :=
    radius_bounded two one (le_refl one)
  have right : Γ ⊢[PRAAx] distanceBounded (qmul twoPoint (quadrature p' z' B' a b N))
      (qmul twoPoint (primitiveDiff p' z' B' a b N)) (two*cost R B' T) b :=
    GaussianRationalRoundedPower.distance_mul_left_one hb two_bound flipped
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hE hb left right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsBarrierSum
