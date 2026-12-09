import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinFiniteDirichlet
import IPRADerivations.Core.OrderTactics

/-!
# The upper Mellin endpoint of row `m` decays like `1/m`

The prime Mellin quadrature of `PrimeRemainderMellinFiniteDirichlet` carries, for every row `m`, the upper
endpoint term (`PrimeRemainderMellinDirichletAtom.endpoint p z B m a b` at `a/b = T = E^W`)

  `K_m(T) = (1/m)·T^{1−s}/(1−s) − T^{−s}/(−s)`        (`z/B = −s`, `Re s ≥ 1 + 1/W`),

the value at the cutoff of the primitive of `x ↦ x^{−s}·(x − m)/m` (both powers are read at the observation
clock `p`, the inverses `1/(1−s)`, `1/(−s)` are the named ones, each bounded by `B`).
`PrimeRemainderMellinStrictRight.original_endpoint_decay` bounds `|K_m(T)|` by `8B/E`: it bounds both powers by
`T^{−1/W} = 1/E` and discards the factor `1/m` and the extra factor `1/T` of `T^{−s} = T^{1−s}/T`. The true size is
`B·(1/m + 1/T)/E`, and this module proves it:

* `shifted_down`: `T^{−s} ≈ (b/a)·T^{1−s}`, the power at `y` against `1/T` times the power at the shifted
  parameter, within `b·2(T+1)/(a·2^p)` (`a/b = T`; the public form of the private
  `PrimeRemainderMellinHinge.negative_power_observation`).
* `endpoint_decay_general`: if `E^W·E ≤ 2^p` (the observation clock pays `T·E`, not only `E`), then
  `|K_m(T)| ≤ B·(4·T + 8·m)/(m·T·E) = 4B/(m·E) + 8B/(T·E)`.
* `endpoint_decay`: on a live row (`m ≤ T`), `|K_m(T)| ≤ 12·B/(m·E)`.

Computation. With `U = 2^p`, `X = T^{1−s}` and `Y = T^{−s}` as observed powers,
`|X| ≤ ((U+E)·U + 2·U·E)/(U·E·U) ≤ 4/E` (`real_cutoff_power` and `power_norm_transfer`, using `E ≤ U`),
`|Y| ≤ |X|/T + 2(T+1)/(T·U) ≤ 4/(T·E) + 4/(T·E)` (using `T·E ≤ U` and `E ≤ U`), so
`|K_m| ≤ (1/m)·B·4/E + B·8/(T·E)`.

Not proved here: nothing beyond the displayed hypotheses. The clock condition `E^W·E ≤ 2^p` is stronger than the
condition `E ≤ 2^p` of `original_endpoint_decay`; it is not derived from the existing schedules (the precision
programs of `TwistScheduleSmall` pay `bl E` only) and must be added to them. It cannot be dropped: the observation
error of `Y` is of size `1/2^p` in every row, and the rows are weighted by `m ≤ T`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EndpointDecayRow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerPowerIncrement (point)
open GaussianEulerVerticalNativeProjection (argument imaginary_zero)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse inverse_bound separated)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left bounded_difference)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderMellinCutoffDecay (real_cutoff_power)
open PrimeRemainderMellinDirichletAtom (endpoint)
open PrimeRemainderMellinPowerCell (power_shift_diagonal)
open PrimeRemainderMellinPowerProjection (power_norm_transfer)
open PrimeRemainderMellinStrictRight (gap shifted_orders)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **One power down.** The observed power at `y` is `b/a` times the observed power at the shifted
parameter, within `b·2(T+1)/(a·2^p)`. -/
theorem shifted_down (p y B a b T : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source y B a b)
    (ht : Γ ⊢[PRAAx] le a (T*b)) :
    Γ ⊢[PRAAx] distanceBounded (point p y B a b)
      (qmul (radiusPoint b a) (point p (shifted y B) B a b)) (b*(two*(T+one))) (a*unit p) := by
  let Q := point p y B a b
  have hp := unit_positive (Γ := Γ) p
  exact distance_congr
    ((qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_congr (.eqRefl _) (fraction_is_radius_point a b h.andE₂.andE₂)).eqTrans
        (GaussianRationalTravelScaling.inverse_radius a b h.andE₂.andE₁ h.andE₂.andE₂)) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans
          (qmul_one_right Q (GaussianRadiusExponentialName.sample_canonical _ _ _ _)))))
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left h.andE₂.andE₁ hp (radius_bounded b a h.andE₂.andE₁)
      (distance_symmetric (point p (shifted y B) B a b) _ _ (unit p) hp (power_shift_diagonal p y B a b T h ht)))

/-- **The upper endpoint of row `m` decays like `1/m + 1/T`.** With the observation clock paying
`T·E` (`T = E^W`): `|K_m(T)| ≤ B·(4T + 8m)/(m·T·E)`. -/
theorem endpoint_decay_general (p z R B m E W b : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (paid : Γ ⊢[PRAAx] le (pw E W*E) (unit p))
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B)
    (hw : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (shifted z B) B) R B one)
    (hv : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hmarg : Γ ⊢[PRAAx] gap z B W) :
    Γ ⊢[PRAAx] bounded (endpoint p z B m (pw E W*b) b)
      (B*((num 4)*pw E W+(num 8)*m)) ((m*pw E W)*E) := by
  let T := pw E W
  let U := unit p
  let y := shifted z B
  let x := shifted y B
  let X := point p x B (b*T) b
  let Y := point p y B (b*T) b
  let r := radiusPoint one m
  let ρ := radiusPoint b (b*T)
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le hE W
  have ha : Γ ⊢[PRAAx] le one (b*T) := positive_product _ _ hb hT
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hTE : Γ ⊢[PRAAx] le one (T*E) := positive_product _ _ hT hE
  have hmE : Γ ⊢[PRAAx] le one (m*E) := positive_product _ _ hm hE
  have hEU : Γ ⊢[PRAAx] le E U :=
    le_trans (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E hT)) paid
  have hw' : Γ ⊢[PRAAx] GaussianEulerVerticalExponentReference.source x R B (b*T) b :=
    .andI (.andI hw.andE₁ hw.andE₂.andE₂) (.andI ha hb)
  let _ := hv
  -- the power `T^{1−s}`
  have hX : Γ ⊢[PRAAx] bounded X (num 4) E := by
    refine bounded_radius_mono X _ _ (num 4) E ?_ hE ?_
      (power_norm_transfer p x R B (b*T) b (U+E) (U*E) hw' (positive_product _ _ hU hE)
        (real_cutoff_power p (argument x) R B E W b hE hW hR
          (.andI (GaussianEulerVerticalNativeProjection.upper_source x R B hw'.andE₁) hw'.andE₂)
          (GaussianEulerRealPowerLowerOrder.coefficient_axis _ _ s.andE₁ (imaginary_zero x))
          (shifted_orders z B W s.andE₁ hW hmarg).andE₁))
    · ipra_pos [hU, hE]
    · ipra_le! with [mul_le_mul_left (U*E) hEU]
  -- the first endpoint term `(1/m)·T^{1−s}/(1−s)`
  have hrQ : Γ ⊢[PRAAx] bounded (qmul r (qmul (inverse y B) X)) (one*(B*num 4)) (m*E) :=
    bounded_product r (qmul (inverse y B) X) one m (B*num 4) E hm hE (radius_bounded one m hm)
      (bounded_product_one_left hE (inverse_bound y B s') hX)
  -- the power `T^{−s}` is `T^{1−s}/T` up to the observation error
  have obs' : Γ ⊢[PRAAx] distanceBounded Y (qmul ρ X) (num 4) (T*E) := by
    refine distance_radius_mono _ _ _ _ _ _ ?_ hTE ?_
      (shifted_down p y B (b*T) b T (.andI s.andE₁ (.andI ha hb)) (le_congr (.eqRefl _) (mul_comm b T) (le_refl _)))
    · ipra_pos [ha, hU]
    · dsimp only [T, U] at *
      ipra_le! with [mul_le_mul_left (b*pw E W) paid, mul_le_mul_left (b*pw E W) hEU]
  have hY : Γ ⊢[PRAAx] bounded Y (num 4+num 4) (T*E) := by
    refine norm_from_distance_same hTE obs' (bounded_radius_mono _ _ _ _ _ (positive_product _ _ ha hE) hTE ?_
      (bounded_product ρ X b (b*T) (num 4) E ha hE (radius_bounded b (b*T) ha) hX))
    ipra_le!
  -- the second endpoint term `T^{−s}/(−s)`
  have read : Γ ⊢[PRAAx] endpoint p z B m (b*T) b ≐ endpoint p z B m (T*b) b := by
    ipra_congr (endpoint (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
      [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,mul_comm b T,.eqRefl b] using
      [endpoint,PrimeRemainderMellinHinge.paired,GaussianEulerPowerIncrement.point]
  refine bound_congr read (.eqRefl _) (.eqRefl _)
    (GaussianMonicResidualRadius.bounded_cancel _ _ _ E (positive_product _ _ (positive_product _ _ hm hT) hE) hE
      (bound_congr (.eqRefl _) ?_ ?_
        (bounded_difference (qmul r (qmul (inverse y B) X)) (qmul (inverse z B) Y)
          (one*(B*num 4)) (m*E) (B*(num 4+num 4)) (T*E) hmE hTE hrQ
          (bounded_product_one_left hTE (inverse_bound z B s) hY))))
  · ipra_ring
  · ipra_ring

/-- **The upper endpoint of a live row decays like `1/m`.** If `m ≤ T = E^W` and the observation clock
pays `T·E`, then `|K_m(T)| ≤ 12·B/(m·E)`. -/
theorem endpoint_decay (p z R B m E W b : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m)
    (hmT : Γ ⊢[PRAAx] le m (pw E W))
    (paid : Γ ⊢[PRAAx] le (pw E W*E) (unit p))
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B)
    (hw : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (shifted z B) B) R B one)
    (hv : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hmarg : Γ ⊢[PRAAx] gap z B W) :
    Γ ⊢[PRAAx] bounded (endpoint p z B m (pw E W*b) b) ((num 12)*B) (m*E) := by
  refine bounded_radius_mono _ _ _ _ _ ?_ ?_ ?_
    (endpoint_decay_general p z R B m E W b hE hW hR hb hm paid s s' hw hv hmarg)
  · ipra_pos [hm, pw_one_le hE W, hE]
  · ipra_pos [hm, hE]
  · ipra_le! with [mul_le_mul_left (B*m*E) hmT]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EndpointDecayRow
