import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinFiniteDirichlet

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
  let U := unit p
  let Q := point p y B a b
  let P := point p (shifted y B) B a b
  let r := radiusPoint b a
  have hp := unit_positive (Γ := Γ) p
  have ha := h.andE₂.andE₁
  have hb := h.andE₂.andE₂
  have cross := power_shift_diagonal p y B a b T h ht
  have read : Γ ⊢[PRAAx] qmul r (qmul (fraction a b) Q) ≐ Q :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_congr (.eqRefl _) (fraction_is_radius_point a b hb)).eqTrans
        (GaussianRationalTravelScaling.inverse_radius a b ha hb)) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans
          (qmul_one_right Q (GaussianRadiusExponentialName.sample_canonical _ _ _ _))))
  have other := distance_mul_left ha hp (radius_bounded b a ha)
    (distance_symmetric P _ _ U hp cross)
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) other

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
  have paidT : Γ ⊢[PRAAx] le (T*E) U := paid
  have hEU : Γ ⊢[PRAAx] le E U :=
    le_trans (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E hT)) paidT
  have both := shifted_orders z B W s.andE₁ hW hmarg
  have hw' : Γ ⊢[PRAAx] GaussianEulerVerticalExponentReference.source x R B (b*T) b :=
    .andI (.andI hw.andE₁ hw.andE₂.andE₂) (.andI ha hb)
  have hv' : Γ ⊢[PRAAx] GaussianEulerVerticalExponentReference.source y R B (b*T) b :=
    .andI (.andI hv.andE₁ hv.andE₂.andE₂) (.andI ha hb)
  -- the power `T^{1−s}`
  have real : Γ ⊢[PRAAx] bounded (point p (argument x) B (b*T) b) (U+E) (U*E) :=
    real_cutoff_power p (argument x) R B E W b hE hW hR
      (.andI (GaussianEulerVerticalNativeProjection.upper_source x R B hw'.andE₁) hw'.andE₂)
      (GaussianEulerRealPowerLowerOrder.coefficient_axis _ _ s.andE₁ (imaginary_zero x)) both.andE₁
  have hD : Γ ⊢[PRAAx] le one (U*E) := positive_product _ _ hU hE
  have rawX : Γ ⊢[PRAAx] bounded X ((U+E)*U+two*(U*E)) ((U*E)*U) :=
    power_norm_transfer p x R B (b*T) b (U+E) (U*E) hw' hD real
  have padX : Γ ⊢[PRAAx] le (((U+E)*U+two*(U*E))*E) ((num 4)*((U*E)*U)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_right (U*U*E) (mul_le_mul_left ((num 3)*U*E) hEU))
  have hX : Γ ⊢[PRAAx] bounded X (num 4) E :=
    bounded_radius_mono X _ _ (num 4) E (positive_product _ _ hD hU) hE padX rawX
  -- the first endpoint term `(1/m)·T^{1−s}/(1−s)`
  have hQ : Γ ⊢[PRAAx] bounded (qmul (inverse y B) X) (B*num 4) E :=
    bounded_product_one_left hE (inverse_bound y B s') hX
  have hrQ : Γ ⊢[PRAAx] bounded (qmul r (qmul (inverse y B) X)) (one*(B*num 4)) (m*E) :=
    bounded_product r (qmul (inverse y B) X) one m (B*num 4) E hm hE (radius_bounded one m hm) hQ
  -- the power `T^{−s}` is `T^{1−s}/T` up to the observation error
  have hsrc : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source y B (b*T) b := .andI s.andE₁ (.andI ha hb)
  have hat : Γ ⊢[PRAAx] le (b*T) (T*b) := le_congr (.eqRefl _) (mul_comm b T) (le_refl _)
  have obs : Γ ⊢[PRAAx] distanceBounded Y (qmul ρ X) (b*(two*(T+one))) ((b*T)*U) :=
    shifted_down p y B (b*T) b T hsrc hat
  have padObs : Γ ⊢[PRAAx] le ((b*(two*(T+one)))*(T*E)) ((num 4)*((b*T)*U)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*b*T) (add_le_add₂ paidT hEU))
  have obs' : Γ ⊢[PRAAx] distanceBounded Y (qmul ρ X) (num 4) (T*E) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ ha hU) hTE padObs obs
  have hρX : Γ ⊢[PRAAx] bounded (qmul ρ X) (b*num 4) ((b*T)*E) :=
    bounded_product ρ X b (b*T) (num 4) E ha hE (radius_bounded b (b*T) ha) hX
  have hρX' : Γ ⊢[PRAAx] bounded (qmul ρ X) (num 4) (T*E) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ ha hE) hTE
      (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) hρX
  have hY : Γ ⊢[PRAAx] bounded Y (num 4+num 4) (T*E) := norm_from_distance_same hTE obs' hρX'
  -- the second endpoint term `T^{−s}/(−s)`
  have hPz : Γ ⊢[PRAAx] bounded (qmul (inverse z B) Y) (B*(num 4+num 4)) (T*E) :=
    bounded_product_one_left hTE (inverse_bound z B s) hY
  have diff : Γ ⊢[PRAAx] bounded (endpoint p z B m (b*T) b)
      ((one*(B*num 4))*(T*E)+(B*(num 4+num 4))*(m*E)) ((m*E)*(T*E)) :=
    bounded_difference (qmul r (qmul (inverse y B) X)) (qmul (inverse z B) Y)
      (one*(B*num 4)) (m*E) (B*(num 4+num 4)) (T*E) hmE hTE hrQ hPz
  have cancelled : Γ ⊢[PRAAx] bounded (endpoint p z B m (b*T) b) (B*((num 4)*T+(num 8)*m)) ((m*T)*E) :=
    GaussianMonicResidualRadius.bounded_cancel _ _ _ E (positive_product _ _ (positive_product _ _ hm hT) hE) hE
      (bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) diff)
  have read : Γ ⊢[PRAAx] endpoint p z B m (b*T) b ≐ endpoint p z B m (T*b) b := by
    ipra_congr (endpoint (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
      [.eqRefl p,.eqRefl z,.eqRefl B,.eqRefl m,mul_comm b T,.eqRefl b] using
      [endpoint,PrimeRemainderMellinHinge.paired,GaussianEulerPowerIncrement.point]
  exact bound_congr read (.eqRefl _) (.eqRefl _) cancelled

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
  let T := pw E W
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le hE W
  have hmT' : Γ ⊢[PRAAx] le m T := hmT
  have general : Γ ⊢[PRAAx] bounded (endpoint p z B m (T*b) b) (B*((num 4)*T+(num 8)*m)) ((m*T)*E) :=
    endpoint_decay_general p z R B m E W b hE hW hR hb hm paid s s' hw hv hmarg
  have grow : Γ ⊢[PRAAx] le (((num 4)*T+(num 8)*m)*(B*(m*E))) (((num 4)*T+(num 8)*T)*(B*(m*E))) :=
    mul_le_mul_right (B*(m*E)) (add_le_add_left ((num 4)*T) (mul_le_mul_left (num 8) hmT'))
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product _ _ hm hT) hE)
    (positive_product _ _ hm hE) (le_congr (by ipra_ring) (by ipra_ring) grow) general

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EndpointDecayRow
