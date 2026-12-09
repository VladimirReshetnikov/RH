import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeNode
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-!
# The window quadrature against the Mellin prime quadrature, summed over a window

Notation of `WindowBridgeNode`: at the node `i` of a grid `g` (datum `x`, node `a_i/b`) the four
shares are `windowShare` (window density times the Jacobian `1/a_i`, `= (1/b)(Bar_i/D − R(a_i/b))`),
`prefixShare` (the Mellin prime prefix `H(a_i/b)/b`), `centreShare` (`c₋/(bF)`), `barrierShare`
(`Bar_i/(bD)`) and `logShare` (`(fractionalLog_i + φ(q)c₊)/(bφ(q)F)`). For a two-variable body `μ`
(a multiplier `μ_i` at each node: the power `(a_i/b)^{-s}`, a kernel, or their product),
`times μ t` is the body `μ_i·t_i`.

## Results (arbitrary terms, arbitrary context)

* `sum_bridge`: for every multiplier `μ`, every window length `N`, from `sourceReady g x` and the
  near rows `nearRows g N x` (the inputs of `PrimeRemainderDyadicLaplaceQuadrature.positive_grid`):

      Σ_{i<N} μ_i·windowShare_i + Σ_{i<N} μ_i·prefixShare_i + Σ_{i<N} μ_i·centreShare
        = Σ_{i<N} μ_i·barrierShare_i + Σ_{i<N} μ_i·logShare_i.

* `window_mellin_bridge`: the same with `μ_i = point(p, z/B + 1, a_i/b) ≈ (a_i/b)^{z/B}` the Mellin
  power of `PrimeRemainderMellinPrimeTranspose`; the prime sum is then literally the prime Mellin
  quadrature `Σ_{i<N} nodeBody g p z B`, the left side of `PrimeRemainderMellinDirichletPrefix`,
  `DecayGridConcrete` and `WideRightConcrete.mellin_against_twisted_wide`. So the Mellin-weighted
  window quadrature is (barrier quadrature) + (log/centre quadrature) − (centre quadrature) − (prime
  Mellin quadrature), exactly.

Not proved here: nothing beyond the displayed hypotheses. The barrier, logarithm and centre
quadratures are left as finite sums (their comparison with `2/(s+θ−1)`, `1/(φ(q)(s−1)²)` and
`C/(s−1)` is not done). The window of the continuation carries in addition the kernel `κ_i` (a
power `(b/a_i)^{θ}`) and reads a node-dependent source (`NodeSourceDensity`); with `μ_i = κ_i·(power)`
`sum_bridge` applies to a single-source grid, but the product `κ_i·(a_i/b)^{-s}` is not identified
here with one Mellin power at the shifted point.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum integerCutoff meshScale density sourceReady
  nearAt nearRows subst_sourceReady)
open PrimeRemainderMellinPrimeTranspose (nodeBody nodePrime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeNode (windowShare prefixShare centreShare barrierShare logShare node_bridge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The bodies -/

/-- The body `μ_i·t_i`. -/
def times (μ t : PTm 2) : PTm 2 := qmul μ t

def windowBody (g : Grid) : PTm 2 := windowShare g (var 0) (var 1)
def prefixBody (g : Grid) : PTm 2 := prefixShare g (var 0) (var 1)
def centreBody (g : Grid) : PTm 2 := centreShare g (var 1)
def barrierBody (g : Grid) : PTm 2 := barrierShare g (var 0) (var 1)
def logBody (g : Grid) : PTm 2 := logShare g (var 0) (var 1)

theorem times_at (μ t : PTm 2) (i x : PTm n) :
    inst2 (times μ t) i x = qmul (inst2 μ i x) (inst2 t i x) := by
  simp [inst2,times,GaussianRationalHorner.subst_qmul]

theorem window_body_at (g : Grid) (i x : PTm n) : inst2 (windowBody g) i x = windowShare g i x := by
  simp [inst2,windowBody,windowShare,density,nodeDen,nodeNum,integerCutoff,meshScale,subst_scalarAt,
    PrimeRemainderPositiveLaplaceDensity.densityPoint,PrimeRemainderPositiveLaplaceDensity.gap,
    PrimeRemainderFractionalCenteredBound.fractionalPos,PrimeRemainderFractionalCenteredBound.fractionalNeg,
    PrimeRemainderFractionalCenteredBound.fractionalDen,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderRationalCutoffMonotonicity.numerator,
    PrimeRemainderDyadicCutoffBound.meshFactor,PrimeRemainderDyadicCutoffBound.rightCutoff]

theorem prefix_body_at (g : Grid) (i x : PTm n) : inst2 (prefixBody g) i x = prefixShare g i x := by
  simp [inst2,prefixBody,prefixShare,nodeNum,nodeDen,integerCutoff,
    PrimeRemainderMellinPrimeRows.normalizedPrefix,PrimeRemainderRationalCutoffMonotonicity.numerator,
    PrimeRemainderMellinPrimeRows.panelMass,PrimeRemainderMellinPrimeRows.sourceMass,
    PrimeRemainderDyadicCutoffBound.rightCutoff,subst_scalarAt]

theorem centre_body_at (g : Grid) (i x : PTm n) : inst2 (centreBody g) i x = centreShare g x := by
  simp [inst2,centreBody,centreShare,nodeDen,subst_scalarAt]

theorem barrier_body_at (g : Grid) (i x : PTm n) : inst2 (barrierBody g) i x = barrierShare g i x := by
  simp [inst2,barrierBody,barrierShare,nodeNum,nodeDen,subst_scalarAt]

theorem log_body_at (g : Grid) (i x : PTm n) : inst2 (logBody g) i x = logShare g i x := by
  simp [inst2,logBody,logShare,nodeNum,nodeDen,meshScale,subst_scalarAt,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderDyadicCutoffBound.meshFactor]

/-- The left body: window, prime prefix and negative centre, each times `μ`. -/
def leftBody (g : Grid) (μ : PTm 2) : PTm 2 :=
  GaussianRationalFiniteSum.addBody
    (GaussianRationalFiniteSum.addBody (times μ (windowBody g)) (times μ (prefixBody g)))
    (times μ (centreBody g))

/-- The right body: barrier and logarithm with the positive centre, each times `μ`. -/
def rightBody (g : Grid) (μ : PTm 2) : PTm 2 :=
  GaussianRationalFiniteSum.addBody (times μ (barrierBody g)) (times μ (logBody g))

theorem left_body_at (g : Grid) (μ : PTm 2) (i x : PTm n) :
    inst2 (leftBody g μ) i x =
      qadd (qadd (qmul (inst2 μ i x) (windowShare g i x)) (qmul (inst2 μ i x) (prefixShare g i x)))
        (qmul (inst2 μ i x) (centreShare g x)) := by
  simp only [leftBody,GaussianRationalFiniteSum.inst2_addBody,times_at,window_body_at,prefix_body_at,
    centre_body_at]

theorem right_body_at (g : Grid) (μ : PTm 2) (i x : PTm n) :
    inst2 (rightBody g μ) i x =
      qadd (qmul (inst2 μ i x) (barrierShare g i x)) (qmul (inst2 μ i x) (logShare g i x)) := by
  simp only [rightBody,GaussianRationalFiniteSum.inst2_addBody,times_at,barrier_body_at,log_body_at]

/-! ### One row and the window -/

/-- **One row**, times an arbitrary multiplier. -/
theorem row_bridge (g : Grid) (μ : PTm 2) (i x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hn : Γ ⊢[PRAAx] nearAt g i x) :
    Γ ⊢[PRAAx] inst2 (leftBody g μ) i x ≐ inst2 (rightBody g μ) i x := by
  rw [left_body_at,right_body_at]
  have node := node_bridge g i x hs hn
  exact (qadd_congr (qmul_add (inst2 μ i x) _ _).eqSymm (.eqRefl _)).eqTrans
    ((qmul_add (inst2 μ i x) _ _).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) node).eqTrans (qmul_add (inst2 μ i x) _ _)))

/-- **The window bridge for an arbitrary multiplier.** -/
theorem sum_bridge (g : Grid) (μ : PTm 2) (N x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x)
    (hn : Γ ⊢[PRAAx] nearRows g N x) :
    Γ ⊢[PRAAx] qadd
        (qadd (GaussianRationalFiniteSum.sum (times μ (windowBody g)) N x)
          (GaussianRationalFiniteSum.sum (times μ (prefixBody g)) N x))
        (GaussianRationalFiniteSum.sum (times μ (centreBody g)) N x) ≐
      qadd (GaussianRationalFiniteSum.sum (times μ (barrierBody g)) N x)
        (GaussianRationalFiniteSum.sum (times μ (logBody g)) N x) := by
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual (leftBody g μ) (rightBody g μ) N x x := by
    unfold GaussianRationalFiniteSum.termsEqual
    ipra_enter [hi] with [hs] using [subst_sourceReady]
    exact row_bridge g μ (var 0) _ hs (hn.allOpen.wk.impE hi)
  have total := GaussianRationalFiniteSum.sum_congr_bounded _ _ N x x rows
  have left := (GaussianRationalFiniteSum.sum_add (Γ := Γ)
      (GaussianRationalFiniteSum.addBody (times μ (windowBody g)) (times μ (prefixBody g)))
      (times μ (centreBody g)) N x).eqTrans
    (qadd_congr (GaussianRationalFiniteSum.sum_add (times μ (windowBody g)) (times μ (prefixBody g)) N x)
      (.eqRefl _))
  have right := GaussianRationalFiniteSum.sum_add (Γ := Γ) (times μ (barrierBody g)) (times μ (logBody g)) N x
  exact left.eqSymm.eqTrans (total.eqTrans right)

/-! ### The Mellin multiplier -/

/-- The Mellin power at the node, `point(p, z/B + 1, a_i/b) ≈ (a_i/b)^{z/B}` (with `z/B = −s`:
`(a_i/b)^{-s}`), the factor of `PrimeRemainderMellinPrimeTranspose.nodePrime`. -/
def mellinPower (g : Grid) (p z B : PTm 1) (i x : PTm n) : PTm n :=
  point (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) (nodeNum g i x) (nodeDen g x)

def mellinBody (g : Grid) (p z B : PTm 1) : PTm 2 := mellinPower g p z B (var 0) (var 1)

/-- The Mellin-weighted prime prefix is the prime Mellin quadrature body, verbatim. -/
theorem prefix_is_node_body (g : Grid) (p z B : PTm 1) :
    times (mellinBody g p z B) (prefixBody g) = nodeBody g p z B := rfl

/-- **The window against the prime Mellin quadrature.** With the Mellin power as multiplier, the
window quadrature plus the prime Mellin quadrature plus the negative-centre quadrature is the barrier
quadrature plus the logarithm-and-positive-centre quadrature. -/
theorem window_mellin_bridge (g : Grid) (p z B : PTm 1) (N x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x) :
    Γ ⊢[PRAAx] qadd
        (qadd (GaussianRationalFiniteSum.sum (times (mellinBody g p z B) (windowBody g)) N x)
          (GaussianRationalFiniteSum.sum (nodeBody g p z B) N x))
        (GaussianRationalFiniteSum.sum (times (mellinBody g p z B) (centreBody g)) N x) ≐
      qadd (GaussianRationalFiniteSum.sum (times (mellinBody g p z B) (barrierBody g)) N x)
        (GaussianRationalFiniteSum.sum (times (mellinBody g p z B) (logBody g)) N x) := by
  have h := sum_bridge g (mellinBody g p z B) N x hs hn
  rw [prefix_is_node_body] at h
  exact h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeSum
