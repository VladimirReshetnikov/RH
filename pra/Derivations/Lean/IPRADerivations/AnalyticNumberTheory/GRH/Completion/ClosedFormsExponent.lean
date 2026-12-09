import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsBarrierWindow

/-!
# The shifted exponent of the barrier quadrature, explicitly

For a Gaussian integer code `z`, a denominator `B ≥ 1` and the barrier exponent `θ = j/w`,
`w = 2j + 2`, the target exponent of `ClosedFormsBarrierWindow` is the native Gaussian fraction

    z'/B' = (w·z + B·(j+2)) / (B·w),

so that `z'/B' − 1 = z/B + (j + 2 − w)/w = z/B − j/w` (`target_coefficient`). With `z/B = −s` this
is `z'/B' = 1 − s − θ`, the exponent of the closed form `2(lo^{1−θ−s} − hi^{1−θ−s})/(s+θ−1)`.

## Results (arbitrary terms, arbitrary context)

* `target_coefficient`: `coefficient(z', B') = coefficient(z/B + 1) + (−j/w)` as canonical
  Gaussian rationals, for `1 ≤ B`;
* `barrier_window_explicit`: `ClosedFormsBarrierWindow.barrier_window` at this `(z', B')`, without
  the hypothesis `hcoef` (replaced by `1 ≤ B`).

Not proved here: nothing beyond the displayed hypotheses; the remaining hypotheses of
`barrier_window_explicit` are those of `barrier_window` except `hcoef`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsExponent

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianEulerIntegrandName (coefficient coefficient_represents)
open GaussianGammaEulerHeadLower (translated)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qnegative distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinPowerSum (primitiveDiff cost)
open SignedGammaWindowSelection.Grid (scalarAt)
open ClosedFormsBarrierSum (start twoPoint barrierTerm)
open ClosedFormsBarrierWindow (nearJ scale clockGuard powerCap barrier_window)
open ClosedFormsBarrierNode (valueBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator code `w·z + B·(j+2)` of the target exponent (`w = 2j + 2`). -/
def targetNum (z B j : PTm n) : PTm n := translated (scale (succ (j+succ j)) z) B (succ (succ j))

/-- The denominator `B·w` of the target exponent. -/
def targetDen (B j : PTm n) : PTm n := B*succ (j+succ j)

/-- **The target exponent**: `z'/B' − 1 = z/B − j/w`. -/
theorem target_coefficient (z B j : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (targetNum z B j) (targetDen B j) ≐
      qadd (coefficient (shifted z B) B) (qnegative (radiusPoint j (succ (j+succ j)))) := by
  have hw : Γ ⊢[PRAAx] le one (succ (j+succ j)) := Common.one_le_succ _
  have hD : Γ ⊢[PRAAx] le one (targetDen B j) := positive_product _ _ hB hw
  ipra_gauss_eq with [hB, hw, hD,
    (GaussianRationalMetric.qsub_canonical _ _ :
      Γ ⊢[PRAAx] GaussianRationalHorner.canonical (coefficient (targetNum z B j) (targetDen B j))),
    coefficient_represents (targetNum z B j) (targetDen B j) hD,
    coefficient_represents (shifted z B) B hB,
    radius_represents j (succ (j+succ j)) hw]
    using [targetNum, targetDen, shifted, translated, radiusNumerator]

/-- **The barrier quadrature in closed form at the explicit shifted exponent.** -/
theorem barrier_window_explicit (g : Grid) (p z B : PTm 1) (p' R T r K N x : PTm n)
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x))
    (hclk : Γ ⊢[PRAAx] clockGuard g p p' r x)
    (cap : Γ ⊢[PRAAx] powerCap g z B N x K)
    (sep : Γ ⊢[PRAAx] separated (targetNum (scalarAt z x) (scalarAt B x) (nearJ g x))
      (targetDen (scalarAt B x) (nearJ g x)))
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source
      (shifted (targetNum (scalarAt z x) (scalarAt B x) (nearJ g x)) (targetDen (scalarAt B x) (nearJ g x))) R
      (targetDen (scalarAt B x) (nearJ g x)) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) p') :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (barrierTerm g p z B) N x)
      (qmul twoPoint (primitiveDiff p' (targetNum (scalarAt z x) (scalarAt B x) (nearJ g x))
        (targetDen (scalarAt B x) (nearJ g x)) (start g x) (nodeDen g x) N))
      (N*valueBudget K*nodeDen g x+two*cost R (targetDen (scalarAt B x) (nearJ g x)) T*scale g r x)
      (scale g r x*nodeDen g x) :=
  barrier_window g p z B p' _ _ R T r K N x
    (target_coefficient (scalarAt z x) (scalarAt B x) (nearJ g x) hB) hclk cap sep hc ht small clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsExponent
