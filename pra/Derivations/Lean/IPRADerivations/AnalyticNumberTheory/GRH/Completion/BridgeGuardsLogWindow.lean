import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogQuadratureSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BridgeGuardsHalfPlane
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BridgeGuardsPowerCap
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The logarithm closed form of a window at a fine grid: error `O(T/b)`

Notation of `LogQuadratureSum` and `ClosedFormsLogSum`: a grid `g` at the datum `x`, `b = 2^v`
(`v` the grid clock), the power clock `p` (`U = 2^p`), the log clock `t = logClock ∸ v` (`V = 2^t`),
the window `a₀ = start g x`, `N` nodes, `a₀ + N ≤ T·b`, `F = H!` (`H` the horizon), `c₊` the positive
centre, `K` the cap of the Mellin power name, `R` the compact radius. `LogQuadratureSum.log_window_closed`
bounds the distance of the window's log sum `Σ_{i<N} μ_i·logShare_i` to its closed form by

    ((N·8K·b²UV + N·cellNumerator·bV)·F·b + c₊·cost·(bV·b²UV)) / ((bV·b²UV)·F·b),

which is not small unless both clocks are fine. Proved here:

* `cell_cost_le`: for `1 ≤ b`, `b² ≤ U`, `b² ≤ V`, the error numerator of one cell is
  `cellNumerator p t R B T b ≤ cellCost R B T · U·V`, with the explicit program
  `cellCost R B T = shapeCap·(curvature + clockCost) + 3·M·B + 2·B·(T+1) + 4·M`
  (`M = majorant(R, 1, T)` the compact power cap, `shapeCap = B·Λ + B·B`); so one cell costs
  `cellCost/b²` and the window `N·cellCost/b² ≤ T·cellCost/b`;
* `log_window_dyadic`: **under `2v ≤ p` and `2v ≤ t`**,

      |Σ_{i<N} μ_i·logShare_i − closed form| ≤ (F·T·(8K + cellCost R B T) + c₊·cost R B T) / (F·b),

  i.e. `≤ T·(8K + cellCost)/b + (c₊/F)·cost/b = O(T/b)` for fixed `K, R, B, T` (in the style of
  `PrimeRemainderMellinPowerSum.dyadic_primitive`); the closed form is that of `log_window_closed`
  (`(1/h)·Φ|_{lo}^{hi} + (c₊/F)·[y^{Z/B}/(Z/B)]_{lo}^{hi}`);
* `log_window_checked`: the same with the cap and the disk of `Z = z/B + 1` discharged
  (`BridgeGuardsPowerCap.log_guards_window`, `BridgeGuardsHalfPlane.compact_of_shifted`): from the one
  disk guard `|Z + B| ≤ R·B` it holds at the radius `R + 1` with `K = powerCapBound (R+2) T`.

Not proved here: nothing is open. The remaining hypotheses of `log_window_dyadic` are those of
`log_window_closed` (`1 ≤ q`, `logGuards` with the cap `K`, `separated`, the disks of `Z` and `Z + B`,
`a₀ + N ≤ T·b`, `R + 1 ≤ a₀`, `2v ≤ p`) and the new log clock guard `2v ≤ t`; those of
`log_window_checked` are `1 ≤ q`, `separated`, the disk of `Z + B` at radius `R`, `a₀ + N ≤ T·b`,
`R + 2 ≤ a₀`, `2v ≤ p`, `2v ≤ t` and the harmonic horizon at the right end
`m·((a₀ + N) + b) ≤ H`. All are checkable guards.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BridgeGuardsLogWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerExponentCompactBounds (source)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianDominantPairAlgebra (radiusPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen meshScale)
open PrimeRemainderMellinPowerSum (primitiveDiff cost)
open SignedGammaWindowSelection.Grid (scalarAt)
open ClosedFormsBarrierSum (start)
open ClosedFormsLogSum (logPrimitiveDiff logTerm tot horizonFact logClockOf panelZ logGuards)
open LogQuadratureCell (cellNumerator cellDenominator shapeCap cell_denominator_positive)
open LogQuadratureSum (log_window_closed)
open BridgeGuardsPowerCap (powerCapBound log_guards_window)
open BridgeGuardsHalfPlane (compact_of_shifted compact_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### One cell at fine clocks -/

/-- The cost of one cell at fine clocks:
`shapeCap·(curvature + clockCost) + 3·M·B + 2·B·(T+1) + 4·M`. -/
def cellCost (R B T : PTm n) : PTm n :=
  shapeCap B T*(GaussianEulerPowerIncrement.curvature R one T one+PrimeRemainderMellinPowerCell.clockCost R T)+
    (two*(GaussianEulerCompactPowerMajorant.majorant R one T*B)+GaussianEulerCompactPowerMajorant.majorant R one T*B+
      (two*(B*(T+one))+two*(two*GaussianEulerCompactPowerMajorant.majorant R one T)))

/-- The polynomial inequality behind `cell_cost_le`, in atoms. -/
theorem cell_poly (S K C M B T b U V : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hU : Γ ⊢[PRAAx] le (b*b) U)
    (hV : Γ ⊢[PRAAx] le (b*b) V) :
    Γ ⊢[PRAAx] le ((S*(K*U+C*(b*b)))*V+(M*(B*(V+two*(b*b))))*U+(B*(one*(two*(T+one))))*(b*V)+
        (M*(two*V+two*b))*U)
      ((S*(K+C)+(two*(M*B)+M*B+(two*(B*(T+one))+two*(two*M))))*(U*V)) := by
  ipra_le 𝔞 S*𝔞 C*𝔞 V*sl hU+2*𝔞 M*𝔞 B*𝔞 U*sl hV+2*𝔞 B*(𝔞 T+1)*𝔞 V*(sl hU+𝔞 b*sl hb)+
    2*𝔞 M*𝔞 U*(sl hV+𝔞 b*sl hb)

/-- **One cell at fine clocks**: `cellNumerator ≤ cellCost·U·V` for `b² ≤ U`, `b² ≤ V`. -/
theorem cell_cost_le (p t R B T b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hU : Γ ⊢[PRAAx] le (b*b) (unit p))
    (hV : Γ ⊢[PRAAx] le (b*b) (unit t)) :
    Γ ⊢[PRAAx] le (cellNumerator p t R B T b) (cellCost R B T*(unit p*unit t)) :=
  cell_poly (shapeCap B T) (GaussianEulerPowerIncrement.curvature R one T one) (PrimeRemainderMellinPowerCell.clockCost R T)
    (GaussianEulerCompactPowerMajorant.majorant R one T) B T b (unit p) (unit t) hb hU hV

/-! ### The window -/

/-- The polynomial inequality behind `log_window_dyadic`, in atoms: the bound of `log_window_closed`
against `(F·T·(8K + Y) + c·C)/(F·b)`. -/
theorem window_poly (N K X Y c C F b U V T : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hV : Γ ⊢[PRAAx] le (b*b) V)
    (hN : Γ ⊢[PRAAx] le N (T*b)) (hX : Γ ⊢[PRAAx] le X (Y*(U*V))) :
    Γ ⊢[PRAAx] le
      ((((N*(one*((one*K)*num 8)))*((b*b)*(U*V))+(one*(N*X))*((b*one)*V))*(F*b)+
          (c*C)*(((b*one)*V)*((b*b)*(U*V))))*(F*b))
      ((F*(T*(num 8*K+Y))+c*C)*((((b*one)*V)*((b*b)*(U*V)))*(F*b))) := by
  ipra_le 𝔞 F*𝔞 b*𝔞 F*(𝔞 (num 8)*𝔞 K*𝔞 b^3*𝔞 U*𝔞 V*(𝔞 T*sl hV+𝔞 T*𝔞 b*sl hb+sl hN)+
    𝔞 b^2*𝔞 V*(𝔞 Y*𝔞 U*𝔞 V*sl hN+𝔞 N*sl hX))

/-- `b² ≤ 2^c` from `2v ≤ c`, `b = 2^v`. -/
theorem square_le_unit (v c : PTm n) (h : Γ ⊢[PRAAx] le (v+v) c) : Γ ⊢[PRAAx] le (unit v*unit v) (unit c) :=
  le_congr (pw_add two v v) (.eqRefl _) (pw_le_pw_exp Common.one_le_two h)

/-- **The logarithm closed form of a window at fine clocks**: error `O(T/b)`. -/
theorem log_window_dyadic (g : Grid) (p z B : PTm 1) (R T K N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x))
    (guards : Γ ⊢[PRAAx] logGuards g z B N x K)
    (sep : Γ ⊢[PRAAx] separated (panelZ z B x) (scalarAt B x))
    (hz : Γ ⊢[PRAAx] source (panelZ z B x) R (scalarAt B x) one)
    (hc : Γ ⊢[PRAAx] source (shifted (panelZ z B x) (scalarAt B x)) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt p x))
    (tclock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (logClockOf g x)) :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (logTerm g p z B) N x)
      (qadd (qmul (radiusPoint one (tot g x))
          (logPrimitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (logClockOf g x) (start g x) (nodeDen g x) N))
        (qmul (radiusPoint (scalarAt g.centerPos x) (horizonFact g x))
          (primitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x) (nodeDen g x) N)))
      (horizonFact g x*(T*(num 8*K+cellCost R (scalarAt B x) T))+scalarAt g.centerPos x*cost R (scalarAt B x) T)
      (horizonFact g x*nodeDen g x) := by
  have closed := log_window_closed g p z B R T K N x hq guards sep hz hc ht small clock
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have hU : Γ ⊢[PRAAx] le (nodeDen g x*nodeDen g x) (unit (scalarAt p x)) := square_le_unit _ _ clock
  have hV : Γ ⊢[PRAAx] le (nodeDen g x*nodeDen g x) (unit (logClockOf g x)) := square_le_unit _ _ tclock
  have hN : Γ ⊢[PRAAx] le N (T*nodeDen g x) := le_trans (le_add_left _ _) ht
  have hX := cell_cost_le (scalarAt p x) (logClockOf g x) R (scalarAt B x) T (nodeDen g x) hb hU hV
  have hS : Γ ⊢[PRAAx] le one (ClosedFormsLogSum.logScale g x) :=
    positive_product _ _ (positive_product _ _ hb (le_refl one)) (unit_positive _)
  have hF : Γ ⊢[PRAAx] le one (horizonFact g x) := GammaEulerMesh.factorial_positive _
  have hOld := positive_product _ _ (positive_product _ _ hS (cell_denominator_positive (scalarAt p x) (logClockOf g x) _ hb))
    (positive_product _ _ hF hb)
  exact distance_radius_mono _ _ _ _ _ _ hOld (positive_product _ _ hF hb)
    (window_poly N K _ (cellCost R (scalarAt B x) T) (scalarAt g.centerPos x) (cost R (scalarAt B x) T)
      (horizonFact g x) (nodeDen g x) (unit (scalarAt p x)) (unit (logClockOf g x)) T hb hV hN hX)
    closed

/-- **The logarithm closed form of a window, all guards checkable**: `log_window_dyadic` at the
radius `R + 1` with the cap `K = powerCapBound (R+2) T` and the disk of `Z` discharged from the disk of
`Z + B`. -/
theorem log_window_checked (g : Grid) (p z B : PTm 1) (R T N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x))
    (sep : Γ ⊢[PRAAx] separated (panelZ z B x) (scalarAt B x))
    (hc : Γ ⊢[PRAAx] source (shifted (panelZ z B x) (scalarAt B x)) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt p x))
    (tclock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (logClockOf g x))
    (hH : Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (start g x+N) (nodeDen g x) (meshScale g x))
      (scalarAt g.source.horizon x)) :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (logTerm g p z B) N x)
      (qadd (qmul (radiusPoint one (tot g x))
          (logPrimitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (logClockOf g x) (start g x) (nodeDen g x) N))
        (qmul (radiusPoint (scalarAt g.centerPos x) (horizonFact g x))
          (primitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x) (nodeDen g x) N)))
      (horizonFact g x*(T*(num 8*powerCapBound (R+one+one) T+cellCost (R+one) (scalarAt B x) T))+
        scalarAt g.centerPos x*cost (R+one) (scalarAt B x) T)
      (horizonFact g x*nodeDen g x) := by
  have hz : Γ ⊢[PRAAx] source (panelZ z B x) (R+one) (scalarAt B x) one := compact_of_shifted _ R _ one hc
  have hc' : Γ ⊢[PRAAx] source (shifted (panelZ z B x) (scalarAt B x)) (R+one) (scalarAt B x) one :=
    compact_mono _ R (R+one) _ one (le_add_right R one) hc
  have hzz : Γ ⊢[PRAAx] source (scalarAt z x) (R+one+one) (scalarAt B x) one :=
    compact_of_shifted (scalarAt z x) (R+one) (scalarAt B x) one hz
  exact log_window_dyadic g p z B (R+one) T (powerCapBound (R+one+one) T) N x hq
    (log_guards_window g z B (R+one+one) T N x hzz ht hH) sep hz hc' ht small clock tclock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BridgeGuardsLogWindow
