import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PowerCapMellin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgePower
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The left half plane at the Mellin point, and the compact disk of the unshifted exponent

Two small guards of the window bridge's closed forms, as object derivations for arbitrary terms.

## The left half plane (`PowerCapMellin.leftHalf`, i.e. `Re z ≤ 0`)

* `left_half_of_zle`: `Re z ≤ 0` as an integer comparison is `leftHalf z`;
* `point_real_part`, `left_half_point`: at the Mellin point of the class sum,
  `z = mellinPoint a b u v den = −(den·a + i·b·(u − v))` (`MellinBridgePower.mellinPoint`), the real
  part is `Re z = −den·a ≤ 0`, so `leftHalf z` holds for all `a, b, u, v, den` (no hypothesis);
* `left_half_of_gap`: the strict-right margin of the Mellin quadrature
  (`PrimeRemainderMellinStrictRight.gap z B W`: `W·(Re z + B) ≤ −B`, i.e. `Re s ≥ 1 + 1/W` for
  `z/B = −s`) implies `leftHalf z` once `1 ≤ B`: from `W·P + (W·B + B) ≤ W·Q` with `Re z = P − Q`
  and `W·B + B ≥ 1`, the cancellation `Order.lt_of_mul_add_le_mul` gives `P < Q`.

With `left_half_point`, the hypothesis `hz` of `PowerCapMellin.window_shifted_bridge_capped'` is
discharged whenever the Mellin numerator `z(x)` is literally a `mellinPoint`; with
`left_half_of_gap`, whenever the window carries the strict-right gap (`window_shifted_bridge_gap`:
the capped window bridge with `hz` replaced by `gap (z(x)) (B(x)) W`).

## The compact disk (`GaussianEulerExponentCompactBounds.source`)

* `compact_of_shifted`: if `Z + B` lies in the disk of radius `R·B` (`source (shifted Z B) R B E`),
  then `Z` lies in the disk of radius `(R + 1)·B` (`source Z (R+1) B E`), by the triangle inequality
  `|Z| ≤ |Z + B| + |−B|` (`ComplexLogarithmRemainder.bounded_add`);
* `compact_mono`: the disk guard is monotone in the radius `R`.

This is the guard `hz` of `LogQuadratureSum.log_window_closed` (the disk of `Z = z/B + 1`, i.e.
`panelZ`) from its guard `hc` (the disk of `Z + B`), at the radius `R + 1`.

Not proved here: nothing is open; every statement is derived from its displayed hypotheses
(`1 ≤ B` for `left_half_of_gap`; the disk of `Z + B` for `compact_of_shifted`; `R ≤ R'` for
`compact_mono`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BridgeGuardsHalfPlane

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re oneCode scale normSq)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaEulerHeadLower (translated)
open MellinBridgePower (mellinPoint)
open PowerCapMellin (leftHalf)
open PrimeRemainderMellinStrictRight (gap)
open GaussianEulerExponentCompactBounds (source)
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The left half plane -/

/-- `Re z ≤ 0` as an integer comparison is `leftHalf z`. -/
theorem left_half_of_zle (z : PTm n) (h : Γ ⊢[PRAAx] zle (re z) (ZT.ofNat zero)) : Γ ⊢[PRAAx] leftHalf z := by
  have h' : Γ ⊢[PRAAx] le (fstT (fstT z)+zero) (zero+sndT (fstT z)) := h
  exact le_congr (by ipra_ring) (by ipra_ring) h'

/-- The real part of the Mellin point is `−den·a ≤ 0`. -/
theorem point_real_part (a b u v den : PTm n) :
    Γ ⊢[PRAAx] zle (re (mellinPoint a b u v den)) (ZT.ofNat zero) := by
  apply zle_of_toZ (den*a)
  simp only [mellinPoint,PrimeRemainderMellinEulerPower.spectralNumerator,
    ZT.toZ_ofNat,GaussianRootAlgebra.re_neg,GaussianRootAlgebra.re_add,GaussianRootAlgebra.re_scale,
    GaussianDominantPairAlgebra.radiusNumerator,ComplexPhase.numerator,ComplexLogarithmRemainder.eval_re_code]
  try ipra_simps
  ring

/-- **The Mellin point is in the left half plane**: `leftHalf (mellinPoint a b u v den)`. -/
theorem left_half_point (a b u v den : PTm n) : Γ ⊢[PRAAx] leftHalf (mellinPoint a b u v den) :=
  left_half_of_zle _ (point_real_part a b u v den)

/-- **The strict-right gap gives the left half plane**: `gap z B W` and `1 ≤ B` imply `Re z ≤ 0`. -/
theorem left_half_of_gap (z B W : PTm n) (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] gap z B W) :
    Γ ⊢[PRAAx] leftHalf z := by
  let P := fstT (fstT z)
  let Q := sndT (fstT z)
  have h' : Γ ⊢[PRAAx] le ((W*(P+B)+zero*(Q+zero))+B) (zero+(W*(Q+zero)+zero*(P+B))) := h
  have strict : Γ ⊢[PRAAx] le (W*P+(W*B+B)) (W*Q) := le_congr (by ipra_ring) (by ipra_ring) h'
  have hd : Γ ⊢[PRAAx] le (succ zero) (W*B+B) := le_trans hB (le_add_left B (W*B))
  exact le_of_lt (Order.lt_of_mul_add_le_mul hd strict)

open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen weightBody sourceReady nearRows) in
open SignedGammaWindowSelection.Grid (scalarAt) in
open WindowBridgeSum (times barrierBody centreBody mellinBody) in
open KernelShiftBridge (shiftedZ shiftedB) in
/-- **The capped window bridge under the strict-right gap**: `PowerCapMellin.window_shifted_bridge_capped'`
with `leftHalf (z(x))` replaced by `gap (z(x)) (B(x)) W`. -/
theorem window_shifted_bridge_gap (g : Grid) (p z B : PTm 1) (N x m L W : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x) (hr : Γ ⊢[PRAAx] DensityUpperMass.nodeRange g N L x)
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) (hW : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hm : Γ ⊢[PRAAx] le m (scalarAt p x)) (hq : Γ ⊢[PRAAx] le m (scalarAt g.kernelClock x))
    (guard : Γ ⊢[PRAAx] KernelCapWindow.kernelGuard g N x)
    (hgap : Γ ⊢[PRAAx] gap (scalarAt z x) (scalarAt B x) W) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (GaussianRationalFiniteSum.sum (times (mellinBody g p z B) (weightBody g)) N x)
      (GaussianRationalMetric.qsub
        (GaussianRationalHorner.qadd
          (GaussianRationalFiniteSum.sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (barrierBody g)) N x)
          (GaussianRationalFiniteSum.sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (WindowBridgeSum.logBody g)) N x))
        (GaussianRationalHorner.qadd
          (GaussianRationalFiniteSum.sum (PrimeRemainderMellinPrimeTranspose.nodeBody g p (shiftedZ g z B) (shiftedB g B)) N x)
          (GaussianRationalFiniteSum.sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (centreBody g)) N x)))
      (N*((two+L+scalarAt g.centerPos x)*KernelShiftPower.powerError (two*two) two)) (nodeDen g x*unit m) :=
  PowerCapMellin.window_shifted_bridge_capped' g p z B N x m L hs hn hr hB hW hm hq guard
    (left_half_of_gap _ _ W hB hgap)

/-! ### The compact disk -/

/-- `|1| ≤ 1`. -/
theorem one_code_bounded : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded (oneCode : PTm n) one :=
  le_congr ComplexLogarithmRemainder.normSq_one.eqSymm (by ipra_ring) (le_refl one)

/-- `Z = (Z + B) + (−B)` as far as the norm sees. -/
theorem norm_unshift (Z B : PTm n) :
    Γ ⊢[PRAAx] normSq (ComplexLogarithmRemainder.add (shifted Z B) (ComplexLogarithmRemainder.neg (scale B oneCode))) ≐
      normSq Z := by
  apply deriveNat
  rw [ComplexLogarithmRemainder.normSq_eval,ComplexLogarithmRemainder.normSq_eval]
  simp only [shifted,translated,GaussianRootAlgebra.re_add,GaussianRootAlgebra.im_add,GaussianRootAlgebra.re_neg,
    GaussianRootAlgebra.im_neg,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,GaussianRootAlgebra.re_one,
    GaussianRootAlgebra.im_one]
  try ipra_simps
  ring

/-- **The disk of the unshifted exponent**: `|Z + B| ≤ R·B` gives `|Z| ≤ (R + 1)·B`. -/
theorem compact_of_shifted (Z R B E : PTm n) (h : Γ ⊢[PRAAx] source (shifted Z B) R B E) :
    Γ ⊢[PRAAx] source Z (R+one) B E := by
  have hB1 : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded (ComplexLogarithmRemainder.neg (scale B oneCode)) (B*one) :=
    ComplexLogarithmRemainder.bounded_neg (ComplexLogarithmRemainder.bounded_scale B one_code_bounded)
  have sum := ComplexLogarithmRemainder.bounded_add h.andE₂.andE₂ hB1
  have bound : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded Z ((R+one)*B) :=
    le_congr (norm_unshift Z B) (by ipra_ring) sum
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ bound)

/-- The disk guard is monotone in the radius. -/
theorem compact_mono (Z R R' B E : PTm n) (hR : Γ ⊢[PRAAx] le R R') (h : Γ ⊢[PRAAx] source Z R B E) :
    Γ ⊢[PRAAx] source Z R' B E := by
  have h' : Γ ⊢[PRAAx] le (normSq Z) ((R*B)*(R*B)) := h.andE₂.andE₂
  have bound : Γ ⊢[PRAAx] le (normSq Z) ((R'*B)*(R'*B)) := by
    ipra_le sl h'+𝔞 B*𝔞 B*sl hR*(𝔞 R'+𝔞 R)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ bound)

/-- The disk of `Z` from the disk of `Z + B`, at any radius `R' ≥ R + 1`. -/
theorem compact_of_shifted_le (Z R R' B E : PTm n) (hR : Γ ⊢[PRAAx] le (R+one) R')
    (h : Γ ⊢[PRAAx] source (shifted Z B) R B E) : Γ ⊢[PRAAx] source Z R' B E :=
  compact_mono Z (R+one) R' B E hR (compact_of_shifted Z R B E h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BridgeGuardsHalfPlane
