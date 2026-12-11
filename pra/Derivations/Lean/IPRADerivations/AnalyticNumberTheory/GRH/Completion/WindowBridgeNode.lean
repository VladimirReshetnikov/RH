import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFractionalCenteredBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDensity
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSumAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The window density at one node: barrier, logarithm, centre and the Mellin prime prefix

Notation of `PrimeRemainderDyadicLaplaceQuadrature`: a grid `g` at the datum `x` has the dyadic
denominator `b = 2^v`, the node `a = b + o + i` (the real point `y = a/b`), the integer cutoff
`k = ⌊a/b⌋ + 1`, the source `g.source` (modulus `q`, cutoff factorial `X`, horizon factorial `F`,
arithmetic coefficients `c_m`), the centres `c₋`, `c₊`, the near order `j`, `w = 2j + 2`, the barrier
denominator `D = 2^u`. The density of the window at the node is
`ρ = densityPoint a b j w D P N Q = a·G/(b·D·Q)` with the clipped gap `G = (Q·Bar + D·N) ∸ D·P`,
`Bar = barrier a b j w D` (the least numerator with `Bar/D ≥ 2·y^{-j/w}`), and the three integers

* `P = φ(q)·(Σ_{m ≤ k} c_m·(a − b·m)₊ + a·X·c₋)` (`fractionalPos`),
* `N = a·X·(fractionalLog a b m F + φ(q)·c₊)` (`fractionalNeg`, `fractionalLog/F = H_{am} − H_{bm}`),
* `Q = φ(q)·a·X·F` (`fractionalDen`).

## The prime part is the hinge, not the step

The prime numerator of the window carries the HINGE `(a − b·m)₊/a = (1 − m/y)₊`, not the indicator
of `m ≤ y`: the window's remainder is `R(y) = H(y) − (H_{am} − H_{bm})/φ(q) − (c₊ − c₋)/F` with
`H(y) = Σ_{m ≤ y} (c_m/(X F))·(1 − m/y)` (`c_m/(X F) ≈` the Λ-weighted twisted class coefficient
over `m`). This `H` is exactly the integrand of the prime Mellin quadrature of
`PrimeRemainderMellinPrimeTranspose`: `normalizedPrefix data a b k x = Σ_m c_m (a − b m)₊ / (X F a b)
= H(a/b)/b`. Its Mellin transform `∫_1^∞ H(y) y^{-s} dy = Σ_m c_m' m^{-s}/(s(s−1))` is the Mellin
atom of `MellinBridgePower`; there is no extra rational factor in `s` between the window's prime
part and the Mellin quadrature.

## Results (arbitrary terms, arbitrary context)

* `prime_share`: `P/(b·Q) = normalizedPrefix data a b k x + c₋/(b·F)` (an exact identity of
  canonical Gaussian rationals; `1 ≤ a`, `1 ≤ b`, `1 ≤ q`);
* `split_cleared`: for any positive `a, b, D, Q` and naturals `Bar, N, P, G` with
  `Q·Bar + D·N = D·P + G`: `(a·G/(b·D·Q))·(1/a) + P/(b·Q) = Bar/(b·D) + N/(b·Q)`;
* `node_bridge`: at a node of a grid, from `sourceReady g x` and the near row `nearAt g i x` (the
  inputs of `positive_row`), with the Jacobian `1/a` of the window:

      ρ·(1/a) + normalizedPrefix + c₋/(b F) = Bar/(b D) + (fractionalLog + φ(q)·c₊)/(b φ(q) F),

  i.e. `(1/b)·(Bar/D − R(y)) = windowShare`, with the Mellin prime prefix `prefixShare` read
  verbatim. The near row is used only to know that the gap is not clipped.

Not proved here: nothing beyond the displayed hypotheses. The identity is at one node of a grid
with ONE source; the continuation's node-source density (`NodeSourceDensity.nodeDensity`) reads at
node `i` the source configured for `k_i` (its own mesh, horizon and centres), so its prime part is
`normalizedPrefix` of that node's source; comparing those per-node coefficients with the fixed
coefficients of a single Mellin source is not done here. The kernel of the window and the power
`(y/A)^{-s}` enter only as multipliers (`WindowBridgeSum`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (qadd qmul)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum integerCutoff meshScale density sourceReady nearAt)
open PrimeRemainderFractionalCenteredBound (fractionalDen fractionalPos fractionalNeg)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinPrimeRows (normalizedPrefix)
open PrimeRemainderPositiveLaplaceBarrier (barrier)
open PrimeRemainderPositiveLaplaceDensity (densityPoint dyadic_density_from_near)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The prime part -/

/-- **The prime part of the window density is the Mellin prime prefix**:
`P/(b·Q) = normalizedPrefix + c₋/(b·F)`. -/
theorem prime_share (data : SmoothingData) (a b k x cneg : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus x)) :
    Γ ⊢[PRAAx] radiusPoint (fractionalPos data a b k x cneg) (b*fractionalDen data a x) ≐
      qadd (normalizedPrefix data a b k x) (radiusPoint cneg (b*fact (scalarAt data.horizon x))) := by
  have hh := totient_positive _ hq
  have hX := GammaEulerMesh.factorial_positive (Γ := Γ) (scalarAt data.cutoff x)
  have hF := GammaEulerMesh.factorial_positive (Γ := Γ) (scalarAt data.horizon x)
  unfold fractionalPos fractionalDen normalizedPrefix PrimeRemainderMellinPrimeRows.panelMass
    PrimeRemainderMellinPrimeRows.sourceMass
  ipra_gauss_eq with [ha, hb, hh, hX, hF] using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-! ### The cleared split of one density sample -/

/-- **The cleared split.** If `Q·Bar + D·N = D·P + G` then
`(a·G/(b·D·Q))·(1/a) + P/(b·Q) = Bar/(b·D) + N/(b·Q)`. -/
theorem split_cleared (a b D Q Bar N P G : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q)
    (live : Γ ⊢[PRAAx] Q*Bar+D*N ≐ D*P+G) :
    Γ ⊢[PRAAx] qadd (qmul (radiusPoint (a*G) (b*D*Q)) (radiusPoint one a)) (radiusPoint P (b*Q)) ≐
      qadd (radiusPoint Bar (b*D)) (radiusPoint N (b*Q)) := by
  ipra_gauss_eq with [ha, hb, hD, hQ, live] using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-! ### The four shares at a node of a grid -/

/-- The window density at the node times the Jacobian `1/a`: `(1/b)·(Bar/D − R(a/b))`. -/
def windowShare (g : Grid) (i x : PTm n) : PTm n :=
  qmul (density g i x) (radiusPoint one (nodeNum g i x))

/-- The Mellin prime prefix at the node, `H(a/b)/b` (the factor of `PrimeRemainderMellinPrimeTranspose.nodePrime`). -/
def prefixShare (g : Grid) (i x : PTm n) : PTm n :=
  normalizedPrefix g.source (nodeNum g i x) (nodeDen g x) (integerCutoff g i x) x

/-- The negative centre over the mesh, `c₋/(b·F)`. -/
def centreShare (g : Grid) (x : PTm n) : PTm n :=
  radiusPoint (scalarAt g.centerNeg x) (nodeDen g x*fact (scalarAt g.source.horizon x))

/-- The barrier over the mesh, `Bar/(b·D)`. -/
def barrierShare (g : Grid) (i x : PTm n) : PTm n :=
  radiusPoint
    (barrier (nodeNum g i x) (nodeDen g x) (scalarAt g.nearOrder x)
      (succ (scalarAt g.nearOrder x+succ (scalarAt g.nearOrder x))) (unit (scalarAt g.barrierClock x)))
    (nodeDen g x*unit (scalarAt g.barrierClock x))

/-- The logarithm and the positive centre over the mesh,
`(fractionalLog + φ(q)·c₊)/(b·φ(q)·F) ≈ (log(a/b)/φ(q) + c₊/F)/b`. -/
def logShare (g : Grid) (i x : PTm n) : PTm n :=
  radiusPoint
    (fractionalLog (nodeNum g i x) (nodeDen g x) (meshScale g x) (fact (scalarAt g.source.horizon x))+
      phi (scalarAt g.source.modulus x)*scalarAt g.centerPos x)
    (nodeDen g x*phi (scalarAt g.source.modulus x)*fact (scalarAt g.source.horizon x))

/-- **The node bridge.** At a live node of a grid, the window density (with its Jacobian), the
Mellin prime prefix and the negative centre add up to the barrier plus the logarithm and the
positive centre. -/
theorem node_bridge (g : Grid) (i x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hn : Γ ⊢[PRAAx] nearAt g i x) :
    Γ ⊢[PRAAx] qadd (qadd (windowShare g i x) (prefixShare g i x)) (centreShare g x) ≐
      qadd (barrierShare g i x) (logShare g i x) := by
  let a := nodeNum g i x; let b := nodeDen g x; let v := scalarAt g.gridClock x
  let j := scalarAt g.nearOrder x; let k := integerCutoff g i x; let m := meshScale g x
  let D := unit (scalarAt g.barrierClock x)
  let cneg := scalarAt g.centerNeg x; let cpos := scalarAt g.centerPos x
  let h := phi (scalarAt g.source.modulus x); let X := fact (scalarAt g.source.cutoff x)
  let F := fact (scalarAt g.source.horizon x); let L := fractionalLog a b m F
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have ha' : Γ ⊢[PRAAx] le (unit v) a := le_add_right _ _
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb ha'
  have hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x) := hs.andE₂.andE₁
  have hh : Γ ⊢[PRAAx] le one h := totient_positive _ hq
  have hX : Γ ⊢[PRAAx] le one X := GammaEulerMesh.factorial_positive _
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hQ : Γ ⊢[PRAAx] le one (fractionalDen g.source a x) := by ipra_metric_pos using [fractionalDen]
  have split := split_cleared a b D (fractionalDen g.source a x) (barrier a b j (succ (j+succ j)) D)
    (fractionalNeg g.source a b m x cpos) (fractionalPos g.source a b k x cneg) _ ha hb hD hQ
    (dyadic_density_from_near g.source a v (scalarAt g.logClock x) j x cneg cpos D ha'
      hs.andE₁ hq hD hs.andE₂.andE₂.andE₂ hn.andE₁ hn.andE₂).andE₁
  have hlog : Γ ⊢[PRAAx] radiusPoint (fractionalNeg g.source a b m x cpos) (b*fractionalDen g.source a x) ≐
      logShare g i x := by
    unfold fractionalNeg fractionalDen logShare
    ipra_gauss_eq with [ha, hb, hh, hX, hF] using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]
  have hwin : Γ ⊢[PRAAx] qadd (windowShare g i x) (qadd (prefixShare g i x) (centreShare g x)) ≐
      qadd (barrierShare g i x) (logShare g i x) := by
    unfold windowShare prefixShare centreShare barrierShare density densityPoint
    ipra_rw [← prime_share g.source a b k x cneg ha hb hq, ← hlog]
    exact split
  exact (GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans hwin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeNode
