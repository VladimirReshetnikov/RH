import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PowerCapOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelShiftBridge
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# A cap on the sampled Mellin power in the left half plane, and the capped window bridge

Notation of `WindowBridgeSum`: for Mellin parameters `p z B` (programs of the datum `x`), a grid `g`
and a node `y_i = a_i/b` (`b = 2^v`, `a_i = b + o + i ≥ b`), the Mellin power is
`M_i = point(p, z/B + 1, y_i)` (`mellinPower`, with `z/B + 1` the Gaussian fraction
`shifted z B` over `B`), the sample at the clock `p` of the named power `y_i^(z/B) = y_i^(-s)`.

For `Re z ≤ 0` (`leftHalf z`: the positive part of the real coordinate of the Gaussian integer
code `z` is at most its negative part), i.e. `Re s ≥ 0`, and `y ≥ 1` the power has modulus at most
`1`. Proved here, as object derivations for free terms:

* `coefficient_nonpositive`: `Re(coefficient(z/B + 1)) = Re(z/B) ≤ 0`;
* `multiplier_bound`: the doubled real multiplier `c + c̄` of any coefficient is bounded by the
  computed bound `U(constantF, c + c̄)` of its constant name (no modulus hypothesis on `z`);
* `power_cap_exact`: for `1 ≤ B`, `1 ≤ b ≤ a` and `Re z ≤ 0`,
  `|point(p, z/B + 1, a/b)| ≤ (2^p + 1)/2^p` at every clock `p`
  (`PowerCapOrder.power_bound` with the real-part bound `R = 0`);
* `mellin_power_cap`: **`|point(p, z/B + 1, a/b)| ≤ 2`**;
* `window_power_cap`: the Mellin cap `termsBounded (mellinBody g p z B) N x 2 1` of
  `KernelShiftBridge.window_shifted_bridge` on every window, from `1 ≤ B(x)` and `Re z(x) ≤ 0`;
* `window_shifted_bridge_capped'`: `KernelShiftBridge.window_shifted_bridge_capped` with
  `K' = 2`, the Mellin cap discharged:

      | Σ_i M_i w_i - ( Σ_i M'_i Bar_i/(bD) + Σ_i M'_i logShare_i
                       - Σ_i nodeBody'_i - Σ_i M'_i c₋/(bF) ) |
        ≤ N (2 + L + c₊) powerError(4, 2) / (b · 2^m).

Not proved here (explicit hypotheses): `Re z(x) ≤ 0` (`leftHalf (scalarAt z x)`); the remaining
hypotheses of `window_shifted_bridge_capped'` are those of `window_shifted_bridge_capped` except
the Mellin cap `pcap` (`sourceReady`, `nearRows`, `nodeRange`, `1 ≤ B(x)`, `1 ≤ W(x)`, the clock
comparisons `m ≤ p(x)`, `m ≤ q(x)`, and the kernel guard).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PowerCapMellin

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re oneCode scale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianEulerUpperPowerCoefficients (realMultiplier upperMultiplier)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode)
open GaussianScalarExponentialProductTail (termsBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen weightBody sourceReady nearRows)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeSum (times barrierBody centreBody mellinBody mellinPower)
open DensityUpperMass (nodeRange)
open KernelShiftPower (powerError)
open KernelShiftBridge (shiftedZ shiftedB mellin_body_at window_shifted_bridge_capped)
open PowerCapOrder (capSource power_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `Re z ≤ 0` for a Gaussian integer code `z`: the positive part of its real coordinate is at most
the negative part. -/
def leftHalf (z : PTm n) : Fm PTm n := le (fstT (fstT z)) (sndT (fstT z))

/-- The computed bound of the doubled real multiplier `c + c̄` of `c = coefficient z B`. -/
def multiplierBound (z B : PTm n) : PTm n :=
  GaussianNameBounds.U GaussianGammaCanonicalExponent.constantF (realMultiplier z B)

ipra_subst leftHalf

theorem left_half_zle (z : PTm n) (h : Γ ⊢[PRAAx] leftHalf z) : Γ ⊢[PRAAx] zle (re z) (ZT.ofNat zero) := by
  show Γ ⊢[PRAAx] le (fstT (fstT z)+zero) (zero+sndT (fstT z))
  exact le_congr (by ipra_ring) (by ipra_ring) h

/-- `Re(coefficient(z/B + 1)) ≤ 0` from `Re z ≤ 0`. -/
theorem coefficient_nonpositive (z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] leftHalf z) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (coefficient (shifted z B) B)) (natCode zero) := by
  let s := re (GaussianRootAlgebra.sub (shifted z B) (scale B oneCode))
  apply RationalArithmetic.order_of_representations _ _ s (ZT.ofNat zero) B one
    (GaussianEulerIntegrandName.coefficient_represents (shifted z B) B hB).andE₁
    (GaussianRationalSyntheticBounds.natCode_represents zero) hB (le_refl one)
  apply PolynomialBisection.zle_congr _ _ (left_half_zle z hz)
  · simp only [s, shifted, GaussianGammaEulerHeadLower.translated, ZT.toZ_mul, ZT.toZ_ofNat,
      GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_add, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one]
    try ipra_simps
    ring
  · simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    try ipra_simps
    try ring

/-- `|c + c̄| ≤ U(constantF, c + c̄)`. -/
theorem multiplier_bound (z B : PTm n) : Γ ⊢[PRAAx] bounded (realMultiplier z B) (multiplierBound z B) one :=
  bound_congr (GaussianGammaCanonicalExponent.constant_at zero (realMultiplier z B)) (.eqRefl _) (.eqRefl _)
    (GaussianNameBounds.sample_bound GaussianGammaCanonicalExponent.constantF (realMultiplier z B) zero
      (GaussianGammaCanonicalExponent.constant_regular _))

/-- `|2 · 0| ≤ M` for every `M`. -/
theorem zero_multiplier_bound (M : PTm n) : Γ ⊢[PRAAx] bounded (upperMultiplier zero) M one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ (two*zero) one M one (le_refl one) (le_refl one)
    (le_of_eq_add (d := M*one) (by ipra_ring)) (GaussianNamedNaturalScale.natural_point_bound _)

/-- The hypotheses of `PowerCapOrder.power_bound` for the Mellin power, with `R = 0`. -/
theorem mellin_source (z B a b : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) (hz : Γ ⊢[PRAAx] leftHalf z) :
    Γ ⊢[PRAAx] capSource (shifted z B) (multiplierBound (shifted z B) B) zero B a b :=
  .andI (.andI hB (multiplier_bound _ _))
    (.andI (.andI (coefficient_nonpositive z B hB hz) (zero_multiplier_bound _))
      (.andI (.andI (le_trans hb hba) hb) hba))

/-- **The Mellin power in the left half plane**: `|point(p, z/B + 1, a/b)| ≤ (2^p + 1)/2^p`. -/
theorem power_cap_exact (p z B a b : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) (hz : Γ ⊢[PRAAx] leftHalf z) :
    Γ ⊢[PRAAx] bounded (point p (shifted z B) B a b) (unit p+one) (unit p) :=
  bound_congr (.eqRefl _) (congrAdd ((congrMul (pw_zero a) (.eqRefl _)).eqTrans (one_mul _)) (pw_zero b))
    ((congrMul (pw_zero b) (.eqRefl _)).eqTrans (one_mul _))
    (power_bound p (shifted z B) (multiplierBound (shifted z B) B) zero B a b (mellin_source z B a b hB hb hba hz))

/-- **The Mellin cap**: `|point(p, z/B + 1, a/b)| ≤ 2` for `1 ≤ B`, `1 ≤ b ≤ a`, `Re z ≤ 0`. -/
theorem mellin_power_cap (p z B a b : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) (hz : Γ ⊢[PRAAx] leftHalf z) :
    Γ ⊢[PRAAx] bounded (point p (shifted z B) B a b) two one := by
  have hU : Γ ⊢[PRAAx] le one (unit p) := unit_positive p
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hU (le_refl one) (by ipra_le! with [hU])
    (power_cap_exact p z B a b hB hb hba hz)

/-! ### The window -/

/-- **One node of the window**: `|M_i| ≤ 2`. -/
theorem node_power_cap (g : Grid) (p z B : PTm 1) (i x : PTm n) (hB : Γ ⊢[PRAAx] le one (scalarAt B x))
    (hz : Γ ⊢[PRAAx] leftHalf (scalarAt z x)) : Γ ⊢[PRAAx] bounded (mellinPower g p z B i x) two one :=
  mellin_power_cap (scalarAt p x) (scalarAt z x) (scalarAt B x) (nodeNum g i x) (nodeDen g x) hB (unit_positive _)
    (le_add_right _ _) hz

/-- **The Mellin cap on a window**: `termsBounded (mellinBody g p z B) N x 2 1`. -/
theorem window_power_cap (g : Grid) (p z B : PTm 1) (N x : PTm n) (hB : Γ ⊢[PRAAx] le one (scalarAt B x))
    (hz : Γ ⊢[PRAAx] leftHalf (scalarAt z x)) : Γ ⊢[PRAAx] termsBounded (mellinBody g p z B) N x two one := by
  unfold termsBounded
  ipra_enter [hi] with [hB, hz] using [subst_scalarAt]
  rw [mellin_body_at]
  simpa [Syn.shift] using node_power_cap g p z B (var 0) (Syn.shift x) hB hz

/-- **The capped window bridge with the Mellin cap discharged** (`K = 4`, `K' = 2`). -/
theorem window_shifted_bridge_capped' (g : Grid) (p z B : PTm 1) (N x m L : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearRows g N x) (hr : Γ ⊢[PRAAx] nodeRange g N L x)
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) (hW : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hm : Γ ⊢[PRAAx] le m (scalarAt p x)) (hq : Γ ⊢[PRAAx] le m (scalarAt g.kernelClock x))
    (guard : Γ ⊢[PRAAx] KernelCapWindow.kernelGuard g N x)
    (hz : Γ ⊢[PRAAx] leftHalf (scalarAt z x)) :
    Γ ⊢[PRAAx] distanceBounded (sum (times (mellinBody g p z B) (weightBody g)) N x)
      (qsub
        (qadd (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (barrierBody g)) N x)
          (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (WindowBridgeSum.logBody g)) N x))
        (qadd (sum (nodeBody g p (shiftedZ g z B) (shiftedB g B)) N x)
          (sum (times (mellinBody g p (shiftedZ g z B) (shiftedB g B)) (centreBody g)) N x)))
      (N*((two+L+scalarAt g.centerPos x)*powerError (two*two) two)) (nodeDen g x*unit m) :=
  window_shifted_bridge_capped g p z B N x m L two hs hn hr hB hW hm hq guard (window_power_cap g p z B N x hB hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PowerCapMellin
