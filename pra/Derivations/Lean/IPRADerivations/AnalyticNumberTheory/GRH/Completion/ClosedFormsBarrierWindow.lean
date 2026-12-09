import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsBarrierNode

/-!
# The Mellin-weighted barrier quadrature of a window in closed form

Notation of `ClosedFormsBarrierSum`: a grid `g` at the datum `x`, `b = 2^v` (`v` the grid clock),
the nodes `a_i = b + o + i`, the first node `a₀ = start g x`, the near order `j`, `w = 2j + 2`
(`θ = j/w`), the barrier clock `u` (`D = 2^u`), the barrier shares `Bar_i/(b·D)`, the Mellin
multiplier `μ_i = point(p, z/B + 1, a_i, b) ≈ y_i^{z/B}` (`p, z, B` programs of the datum), a target
exponent `z'/B'` read at the clock `p'`, and a precision `r`.

## Results (arbitrary terms, arbitrary context)

* `grid_node`: the node comparison at one node `i` of the grid
  (`|μ_i·Bar_i/(b·D) − 2·panel(p', z', B', a_i, b)| ≤ (10 + K)/(b·2^r)`) from the guards below;
* `barrier_nodes`: `ClosedFormsBarrierSum.barrierNodes` for the window of length `N`, with
  `A = valueBudget K = 10 + K` and `E = b·2^r`;
* `barrier_window`: **the barrier quadrature in closed form**,

      |Σ_{i<N} μ_i·Bar_i/(b·D) − 2·primitiveDiff(p', z', B', a₀, b, N)|
          ≤ (N·(10 + K)·b + 2·cost(R, B', T)·b·2^r)/(b·2^r·b),

  where `2·primitiveDiff = 2(hi^{z'/B'} − lo^{z'/B'})/(z'/B')`, `lo = a₀/b`, `hi = (a₀+N)/b`, and with
  `z/B = −s`, `z'/B' = 1 − s − θ` this is `2(lo^{1−θ−s} − hi^{1−θ−s})/(s+θ−1)`. Since `N ≤ T·b`
  (`ht`), the error is at most `(T·(10 + K) + 2·cost(R, B', T))/2^r + …/b`, i.e. `O(2^{−r} + 2^{−v})`
  for fixed `T, K, R, B'`.

The hypotheses of `barrier_window` (all explicit):

* `hcoef : coefGuard`: `z'/B' − 1 = z/B − j/w` as canonical Gaussian rationals (the target exponent
  is the Mellin exponent shifted by the barrier exponent; `ClosedFormsExponent.target_coefficient`
  discharges it for the explicit `z' = w·z + B·(j+2)`, `B' = B·w`);
* `hclk : clockGuard`: `barrierClock(j + (j+1), r) ≤ u` (the barrier denominator is fine enough for
  the precision `r`, `PrimeRemainderPositiveLaplaceBarrierAgreement.barrierClock`), `r ≤ p`, `r ≤ p'`;
* `cap : powerCap`: for every node `i < N`, the universal bound `U(powerF, …)` of the Mellin power
  name at `a_i/b` is at most `K`;
* `sep`, `hc`, `ht`, `small`, `clock`: the inputs of `dyadic_mellin_power` at `z'/B'` (`z'/B' ≠ 0`,
  the compact exponent bound `R`, `a₀ + N ≤ T·b`, `R + 1 ≤ a₀`, `2v ≤ p'`).

Not proved here: an estimate of the cap `K` (the bound program of the power name over the window)
in terms of `T` and `z/B`; it remains the hypothesis `cap`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsBarrierWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (coefficient powerF)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qnegative distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum)
open PrimeRemainderMellinPowerSum (primitiveDiff cost)
open PrimeRemainderPositiveLaplaceBarrierAgreement (barrierClock)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ClosedFormsBarrierSum (start twoPoint barrierTerm doubledPanel panelDatum barrierNodes
  barrier_term_at panel_term_at barrier_closed_form)
open ClosedFormsBarrierNode (mellinData valueBudget node_share)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The near order `j` of the grid at the datum. -/
def nearJ (g : Grid) (x : PTm n) : PTm n := scalarAt g.nearOrder x

/-- The barrier exponent's numerator offset `k = j + (j+1)` (`w = k + 1 = 2j + 2`). -/
def kOrder (g : Grid) (x : PTm n) : PTm n := nearJ g x+succ (nearJ g x)

/-- The error denominator `b·2^r`. -/
def scale (g : Grid) (r x : PTm n) : PTm n := nodeDen g x*unit r

/-- `z'/B' − 1 = z/B − j/w`. -/
def coefGuard (g : Grid) (z B : PTm 1) (z' B' x : PTm n) : Fm PTm n :=
  coefficient z' B' ≐ qadd (coefficient (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x))
    (qnegative (radiusPoint (nearJ g x) (succ (kOrder g x))))

/-- The clocks: `barrierClock(k, r) ≤ u`, `r ≤ p`, `r ≤ p'`. -/
def clockGuard (g : Grid) (p : PTm 1) (p' r x : PTm n) : Fm PTm n :=
  le (barrierClock (kOrder g x) r) (scalarAt g.barrierClock x) ⋏ (le r (scalarAt p x) ⋏ le r p')

/-- The cap of the Mellin power name at the node `i`. -/
def capAt (g : Grid) (z B : PTm 1) (i x K : PTm n) : Fm PTm n :=
  le (GaussianNameBounds.U powerF (mellinData (scalarAt z x) (scalarAt B x) (nodeNum g i x) (nodeDen g x))) K

/-- The cap at every node `i < N`. -/
def powerCap (g : Grid) (z B : PTm 1) (N x K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ capAt g z B (var 0) (Syn.shift x) (Syn.shift K))

ipra_subst nearJ [subst_scalarAt]
ipra_subst kOrder
ipra_subst scale [nodeDen, subst_scalarAt]
ipra_subst coefGuard [subst_scalarAt]
ipra_subst clockGuard [subst_scalarAt, barrierClock, PrimeRemainderPositiveLaplaceBarrierAgreement.powerPrecision,
  PrimeRemainderPositiveLaplaceBarrierPower.powerCost, GaussianFastValueCut.exponent, GaussianFastValueCut.normalizer]
ipra_subst ClosedFormsBarrierSum.panelDatum [ClosedFormsBarrierSum.twoPoint, ClosedFormsBarrierSum.start, nodeDen,
  subst_scalarAt]

/-- **The node comparison at one node of the grid.** -/
theorem grid_node (g : Grid) (p z B : PTm 1) (p' z' B' r K i x : PTm n)
    (hcoef : Γ ⊢[PRAAx] coefGuard g z B z' B' x) (hclk : Γ ⊢[PRAAx] clockGuard g p p' r x)
    (hK : Γ ⊢[PRAAx] capAt g z B i x K) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (barrierTerm g p z B) i x) (inst2 doubledPanel i (panelDatum g p' z' B' x))
      (valueBudget K) (scale g r x) := by
  rw [barrier_term_at]
  have node := node_share (scalarAt p x) (scalarAt z x) (scalarAt B x) z' B' p' (nodeNum g i x) (nodeDen g x)
    (nearJ g x) (kOrder g x) (scalarAt g.barrierClock x) r K (unit_positive _) (le_add_right _ _)
    hcoef hclk.andE₁ hclk.andE₂.andE₁ hclk.andE₂.andE₂ hK
  exact distance_congr (.eqRefl _) (panel_term_at g p' z' B' i x).eqSymm (one_mul _) (.eqRefl _) node

/-- **The node comparison over the window.** -/
theorem barrier_nodes (g : Grid) (p z B : PTm 1) (p' z' B' r K N x : PTm n)
    (hcoef : Γ ⊢[PRAAx] coefGuard g z B z' B' x) (hclk : Γ ⊢[PRAAx] clockGuard g p p' r x)
    (cap : Γ ⊢[PRAAx] powerCap g z B N x K) :
    Γ ⊢[PRAAx] barrierNodes g p z B p' z' B' N x (valueBudget K) (scale g r x) := by
  unfold barrierNodes GaussianRationalRiemannRefinement.termsDistance
  refine .allI (.impI ?_)
  have hcoef' : Γ.map Fm.shift ⊢[PRAAx] coefGuard g z B (Syn.shift z') (Syn.shift B') (Syn.shift x) := by
    simpa [Fm.shift,Syn.shift] using hcoef.shift
  have hclk' : Γ.map Fm.shift ⊢[PRAAx] clockGuard g p (Syn.shift p') (Syn.shift r) (Syn.shift x) := by
    simpa [Fm.shift,Syn.shift] using hclk.shift
  have node := grid_node g p z B (Syn.shift p') (Syn.shift z') (Syn.shift B') (Syn.shift r) (Syn.shift K)
    (var 0) (Syn.shift x) hcoef'.wk hclk'.wk (cap.allOpen.wk.impE Prf.hyp0)
  simpa only [Syn.shift,subst_panelDatum,ClosedFormsBarrierNode.subst_valueBudget,subst_scale] using node

/-- **The Mellin-weighted barrier quadrature against its closed form.** -/
theorem barrier_window (g : Grid) (p z B : PTm 1) (p' z' B' R T r K N x : PTm n)
    (hcoef : Γ ⊢[PRAAx] coefGuard g z B z' B' x) (hclk : Γ ⊢[PRAAx] clockGuard g p p' r x)
    (cap : Γ ⊢[PRAAx] powerCap g z B N x K)
    (sep : Γ ⊢[PRAAx] separated z' B')
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z' B') R B' one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) p') :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (barrierTerm g p z B) N x)
      (qmul twoPoint (primitiveDiff p' z' B' (start g x) (nodeDen g x) N))
      (N*valueBudget K*nodeDen g x+two*cost R B' T*scale g r x) (scale g r x*nodeDen g x) :=
  barrier_closed_form g p z B p' z' B' R T (valueBudget K) (scale g r x) N x
    (barrier_nodes g p z B p' z' B' r K N x hcoef hclk cap)
    (GaussianRationalHorner.positive_product _ _ (unit_positive _) (unit_positive r)) sep hc ht small clock

/-- The barrier body is the body of `WindowBridgeSum.sum_bridge` with the Mellin multiplier. -/
example (g : Grid) (p z B : PTm 1) :
    barrierTerm g p z B = WindowBridgeSum.times (WindowBridgeSum.mellinBody g p z B) (WindowBridgeSum.barrierBody g) :=
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsBarrierWindow
