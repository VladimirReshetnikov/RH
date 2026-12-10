import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DensityUpperCap

/-!
# The remainder part of the node-source density: reduction of its cap to the prime sum

Notation of `HeadGermNodes`: at the node `i` (`a = nodeNum g i x`, `b = nodeDen g x`, packed input
`X = nodeInput g i x = (k_i, x)`), the remainder part of the node-source density is

  `ρ⁻_i = a·D·P/(b·D·Q)`,   `P = fractionalPos data a b k_i X c₋`,   `Q = fractionalDen data a X`,

`data = movingSource S t`, `c₋ = movingNeg S t` at `X`, that is
`ρ⁻_i = (a/b)·(Σ/(a·X!·F) + c₋/F)` with `Σ` the numerator of the smoothed twisted prime sum at the
cutoff `a/b` (`PrimeRemainderRationalCutoffMonotonicity.numerator (arithmeticCoefficient data)`),
`X! = cutoff!`, `F = horizon!`.

* `remainder_density_cap`: **if `P ≤ Q·Cm` then `|ρ⁻_i| ≤ a·Cm/b`**, at a ready node.

This is the only step proved here. The inequality `P ≤ Q·Cm` is a hypothesis. What the tree has
towards it, for a source with cutoff `k`, mesh `M` and horizon `L`:

* `PrimeRemainderRationalCutoffCeiling.smoothing_against_ceiling`: `k·k!·Σ ≤ a·X!·G` with `G` the
  integer smoothed numerator at the ceiling `k` (`a ≤ k·b`, `k ≤ cutoff`);
* `PrimeRemainderHarmonicBound.smoothed_numerator_le`: `G ≤ 2·k·k!·(logNum M F k + 4·F)` under
  `1 ≤ k`, `1 ≤ M`, `M·k ≤ L` and the Chebyshev horizon `M·2^(4k) ≤ L`
  (`HarmonicChebyshev.psi_le`);
* `DensityUpperCap.harmonic_dyadic_upper`: the harmonic logarithm of `k ≤ 2^Lk` is at most `Lk·F`;
* `PrimeRemainderUniformCenterCap.center_column_bound`: `c₊ + c₋ ≤ F·cap(q, d, J)`
  (`NodeJoinCap.moving_centre_cap` extracts the bound of `c₊` only).

Together these would give `Cm = 2·Lk + 8 + cap`. Not in the tree: the two horizon conditions for
the moving source at the packed input of a head node, the bound of `c₋` for the moving source, and
the assembly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundHeadCap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff)
open PrimeRemainderFractionalCenteredBound (fractionalPos fractionalDen)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (movingSource movingNeg)
open NodeSourceDensity (nodeInput nodeReady)
open DensityUpperCap (radius_cap)
open HeadGermNodes (remainderDensity density_den_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- **The cap of the remainder part of the node-source density from a bound of its numerator**:
`P ≤ Q·Cm` gives `|ρ⁻_i| ≤ a·Cm/b`. -/
theorem remainder_density_cap (g : Grid) (S : Inputs) (t : PTm 1) (i x Cm : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x)
    (hP : Γ ⊢[PRAAx] le
      (fractionalPos (movingSource S t) (nodeNum g i x) (nodeDen g x) (integerCutoff g i x)
        (nodeInput g i x) (scalarAt (movingNeg S t) (nodeInput g i x)))
      (fractionalDen (movingSource S t) (nodeNum g i x) (nodeInput g i x)*Cm)) :
    Γ ⊢[PRAAx] bounded (remainderDensity g S t i x) (nodeNum g i x*Cm) (nodeDen g x) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have key : Γ ⊢[PRAAx] le
      (nodeNum g i x*(unit (scalarAt g.barrierClock x)*
        fractionalPos (movingSource S t) (nodeNum g i x) (nodeDen g x) (integerCutoff g i x)
          (nodeInput g i x) (scalarAt (movingNeg S t) (nodeInput g i x)))*nodeDen g x)
      (nodeNum g i x*Cm*(nodeDen g x*unit (scalarAt g.barrierClock x)*
        fractionalDen (movingSource S t) (nodeNum g i x) (nodeInput g i x))) := by
    ipra_le 𝔞 (nodeNum g i x) * 𝔞 (nodeDen g x) * 𝔞 (unit (scalarAt g.barrierClock x)) * sl hP
  exact radius_cap _ _ (nodeNum g i x*Cm) (nodeDen g x) (density_den_positive g S t i x ready) hb key

#print axioms remainder_density_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PositivityBoundHeadCap
