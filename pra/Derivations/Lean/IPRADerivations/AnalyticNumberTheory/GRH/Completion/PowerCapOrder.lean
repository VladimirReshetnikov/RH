import IPRADerivations.Analysis.Euler.PositiveAxis.UpperBounds.GaussianEulerUpperPowerBound
import IPRADerivations.Analysis.Euler.Integration.Parameters.GaussianEulerPowerIncrement

/-!
# The Euler power above time one, with the real-part bound separated from the modulus bound

Notation of `GaussianEulerIntegrandName`: for a Gaussian integer code `z`, a denominator `B ≥ 1`
and a time `y = a/b` (`a, b ≥ 1`), `point(p, z, B, a, b) = ap2 powerF p (powerData z B a b)` is the
sample at the clock `p` of the named power `y^(c)`, `c = z/B − 1` (`coefficient z B`), i.e. of the
exponential of the named product `c · L(a/b)` with the positive rational logarithm `L`.

`GaussianEulerUpperPowerBound.original_power_bound` bounds this sample by `y^R + 2^-p` for
`y ≥ 1`, but under one natural `R` that bounds both the modulus `|z| ≤ R·B` (it sets the radius of
the exponential names that are compared) and the real part `Re c ≤ R` (it sets the comparison
power `y^R`). For a power `y^(-s)` with `Re s ≥ 0` and large `|Im s|` the two roles must be
separated: the radius may be large while the real part is `≤ 0`.

Here the same proof is carried out with two independent parameters (`capSource z M R B a b`):

* `M`: a bound of the doubled real multiplier `|c + c̄| ≤ M` and of the comparison multiplier
  `|2R| ≤ M` (it is only the common radius of the two compared exponential names);
* `R`: the natural bound `Re c ≤ R` of the real part;

together with `1 ≤ B`, `1 ≤ a`, `1 ≤ b` and `b ≤ a`. Proved, as object derivations for free terms:

* `multiplier_order`, `sample_order_at`, `sample_order`, `ordered_exponentials`: the exponential
  of the doubled real part `(c + c̄) · L_h(a/b)` is below the exponential of `2R · L_h(a/b)` as real
  names (`L_h` the harmonic logarithm, whose samples above one are exactly nonnegative);
* `power_square`, `rational_power`, `square_order`: the squared modulus of the power name is
  below the rational power `(a/b)^(2R)`;
* `power_squared_upper`: `|point(s, z, B, a, b)|² ≤ (a/b)^(2R) + 2^-p` at the square clock;
* `power_bound`: **`|point(p, z, B, a, b)| ≤ (a^R 2^p + b^R)/(b^R 2^p)`** at every clock `p`.

Not proved here: nothing beyond the hypotheses collected in `capSource`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PowerCapOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient powerF powerData powerExponentF powerExponentData powerRadius)
open GaussianEulerUpperPowerCoefficients (realMultiplier upperMultiplier)
open GaussianEulerUpperPowerOrder (inputF expF)
open GaussianEulerUpperPowerCompatibility (squareF squareData)
open GaussianEulerUpperPowerBound (query observation numerator denominator denominator_positive query_later)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNamedPositiveExponentialOrder (sampleOrder realOrder)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The hypotheses: `1 ≤ B`, `|c + c̄| ≤ M`, `Re c ≤ R`, `|2R| ≤ M`, `1 ≤ a`, `1 ≤ b`, `b ≤ a`
(`c = z/B − 1`). -/
def capSource (z M R B a b : PTm n) : Fm PTm n :=
  (le one B ⋏ bounded (realMultiplier z B) M one) ⋏
    ((RationalArgmin.rationalLE (fstT (coefficient z B)) (natCode R) ⋏ bounded (upperMultiplier R) M one) ⋏
      (GaussianPositiveRationalLogarithm.source a b ⋏ le b a))

/-- The input `(c + c̄) · L_h(a/b)` at the common multiplier bound `M`. -/
def leftData (M z B a b : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data M (realMultiplier z B) (GaussianHarmonicLogarithmName.data a b)

/-- The input `2R · L_h(a/b)` at the common multiplier bound `M`. -/
def rightData (M R a b : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data M (upperMultiplier R) (GaussianHarmonicLogarithmName.data a b)

/-- The common radius of the two compared exponential names. -/
def radius (M a : PTm n) : PTm n := M*GaussianHarmonicLogarithmName.radius one a

def leftExpData (z M B a b : PTm n) : PTm n := GaussianRadiusExponentialName.data (radius M a) (leftData M z B a b)
def rightExpData (M R a b : PTm n) : PTm n := GaussianRadiusExponentialName.data (radius M a) (rightData M R a b)

ipra_subst capSource
ipra_subst leftData
ipra_subst rightData

/-! ### The order of the doubled real parts and of their exponentials -/

/-- `Re(c + c̄) ≤ 2R` from `Re c ≤ R`. -/
theorem multiplier_order (z R B : PTm n)
    (hre : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (coefficient z B)) (natCode R)) : Γ ⊢[PRAAx]
    RationalArgmin.rationalLE (fstT (realMultiplier z B)) (fstT (upperMultiplier R)) := by
  have sum := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ hre hre
  have rhs := (GaussianRationalSyntheticBounds.natCode_add (Γ := Γ) R R).eqTrans
    (GaussianPositiveExponentialMajorant.natCode_congr (by ipra_ring : Γ ⊢[PRAAx] R+R ≐ two*R))
  exact RationalArgmin.rationalLE_congr (GaussianEulerUpperPowerCoefficients.real_multiplier_scalar z B).eqSymm
    (rhs.eqTrans (GaussianEulerUpperPowerCoefficients.upper_multiplier_scalar R).eqSymm) sum

theorem sample_order_at (p z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    RationalArgmin.rationalLE (fstT (ap2 inputF p (leftData M z B a b))) (fstT (ap2 inputF p (rightData M R a b))) := by
  let s := GaussianBoundedConstantProductName.clock p M
  let l := GaussianHarmonicLogarithmName.sample s a b
  have hr := (GaussianHarmonicLogarithmName.sample_real (Γ := Γ) s a b).andE₂
  have order := RationalArithmetic.multiply_monotone (fstT l) (fstT (realMultiplier z B)) (fstT (upperMultiplier R))
    (GaussianEulerUpperPowerCoefficients.harmonic_sample_nonnegative s a b h.andE₂.andE₂.andE₂).andE₂
    (multiplier_order z R B h.andE₂.andE₁.andE₁)
  have left := (congrFst (GaussianBoundedConstantProductName.sample_at (Γ := Γ) GaussianEulerUpperPowerOrder.logarithmF p M
      (realMultiplier z B) (GaussianHarmonicLogarithmName.data a b))).eqTrans
    ((GaussianPositiveExponentialProduct.real_product _ _ hr).eqTrans (RationalAlgebra.multiply_commutative _ _))
  have right := (congrFst (GaussianBoundedConstantProductName.sample_at (Γ := Γ) GaussianEulerUpperPowerOrder.logarithmF p M
      (upperMultiplier R) (GaussianHarmonicLogarithmName.data a b))).eqTrans
    ((GaussianPositiveExponentialProduct.real_product _ _ hr).eqTrans (RationalAlgebra.multiply_commutative _ _))
  exact RationalArgmin.rationalLE_congr left.eqSymm right.eqSymm order

theorem sample_order (z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    sampleOrder inputF inputF (leftData M z B a b) (rightData M R a b) := by
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      capSource (Syn.shift z) (Syn.shift M) (Syn.shift R) (Syn.shift B) (Syn.shift a) (Syn.shift b) :=
    by simpa [Fm.shift,Syn.shift] using h.shift
  simpa only [sampleOrder,Syn.shift,subst_leftData,subst_rightData] using
    sample_order_at (var 0) (Syn.shift z) (Syn.shift M) (Syn.shift R) (Syn.shift B) (Syn.shift a) (Syn.shift b) hs

/-- `exp((c + c̄) L_h) ≤ exp(2R L_h)` as real names at the common radius. -/
theorem ordered_exponentials (z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    realOrder expF expF (leftExpData z M B a b) (rightExpData M R a b) :=
  GaussianSignedNameExponentialOrder.original_signed_name_order inputF inputF (radius M a) _ _
    (GaussianEulerUpperPowerOrder.product_input _ _ _ _ h.andE₂.andE₂ h.andE₁.andE₂)
    (GaussianEulerUpperPowerOrder.product_input _ _ _ _ h.andE₂.andE₂ h.andE₂.andE₁.andE₂)
    (GaussianEulerUpperPowerOrder.product_real_samples _ _ _ _ (GaussianEulerUpperPowerCoefficients.real_multiplier_axis z B))
    (GaussianEulerUpperPowerOrder.product_real_samples _ _ _ _ (RationalGaussianEmbedding.axis_congr
      (GaussianExponentialRealPartMajorant.embed_natural (two*R)) (RationalGaussianEmbedding.embed_axis _)))
    (sample_order z M R B a b h)

/-! ### The squared modulus against the rational power -/

/-- The squared-modulus name of the power is the exponential of the doubled real part. -/
theorem power_square (z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    crossEquivalent squareF expF (squareData z B a b) (leftExpData z M B a b) :=
  GaussianEulerUpperPowerCompatibility.original_power_square_of_input z B a b M (radius M a)
    (.andI h.andE₁.andE₁ h.andE₂.andE₂.andE₁) h.andE₁.andE₂
    (GaussianEulerUpperPowerOrder.product_input _ _ _ _ h.andE₂.andE₂ h.andE₁.andE₂)

theorem right_integer_input (M R a b : PTm n)
    (ht : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b ⋏ le b a)
    (hU : Γ ⊢[PRAAx] bounded (upperMultiplier R) M one) : Γ ⊢[PRAAx]
    crossEquivalent inputF GaussianHarmonicIntegerExponential.originalExponentF (rightData M R a b)
      (GaussianHarmonicIntegerExponential.originalExponentData (two*R) a b) := by
  let C := upperMultiplier R
  let H := GaussianHarmonicLogarithmName.nameF
  let X := GaussianHarmonicLogarithmName.data a b
  let Y := GaussianPositiveRationalLogarithm.data a b
  have first := GaussianBoundedConstantProductName.ordinary_product_identity H M C X
    (.andI (GaussianHarmonicLogarithmName.name_regular a b ht.andE₁) hU)
  have second := GaussianNameArithmetic.multiply_equivalent GaussianGammaCanonicalExponent.constantF
    GaussianGammaCanonicalExponent.constantF H GaussianPositiveRationalLogarithm.logF C C X Y
    (GaussianGammaCanonicalExponent.constant_regular C) (GaussianGammaCanonicalExponent.constant_regular C)
    (GaussianHarmonicLogarithmName.name_regular a b ht.andE₁) (GaussianPositiveRationalLogarithm.name_regular a b ht.andE₁)
    (GaussianNameEquivalence.diagonal_refl _ C)
    (GaussianNameEquivalence.cross_to_diagonal _ _ _ _
      (cross_symm _ _ _ _ (GaussianHarmonicLogarithmName.cross_original a b ht.andE₁)))
  exact cross_trans _ _ _ _ _ _ first second

/-- The comparison exponential is the rational power `(a/b)^(2R)`. -/
theorem rational_power (M R a b : PTm n)
    (ht : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b ⋏ le b a)
    (hU : Γ ⊢[PRAAx] bounded (upperMultiplier R) M one) : Γ ⊢[PRAAx]
    crossEquivalent expF GaussianGammaCanonicalExponent.constantF (rightExpData M R a b)
      (GaussianHarmonicIntegerExponential.rationalPower a b (two*R)) := by
  have time : Γ ⊢[PRAAx] GaussianHarmonicIntegerExponential.source a b one a :=
    .andI (le_refl one) (GaussianEulerUpperPowerOrder.actual_time_domain a b ht)
  have target := GaussianGammaFiniteApproximantName.exponential_input GaussianHarmonicIntegerExponential.originalExponentF
    (GaussianHarmonicIntegerExponential.originalExponentData (two*R) a b)
    (GaussianHarmonicIntegerExponential.original_exponent_regular (two*R) a b one a time)
  have proper := GaussianExponentialRadiusIndependence.independent_radii_proper inputF
    GaussianHarmonicIntegerExponential.originalExponentF (radius M a)
    (GaussianHarmonicIntegerExponential.originalRadius (two*R) a b) (rightData M R a b)
    (GaussianHarmonicIntegerExponential.originalExponentData (two*R) a b)
    (GaussianEulerUpperPowerOrder.product_input _ _ _ _ ht hU) target (right_integer_input M R a b ht hU)
  exact cross_trans _ _ _ _ _ _ proper
    (GaussianHarmonicIntegerExponential.original_integer_exponential (two*R) a b one a time)

theorem square_order (z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    realOrder squareF GaussianGammaCanonicalExponent.constantF (squareData z B a b)
      (GaussianHarmonicIntegerExponential.rationalPower a b (two*R)) :=
  GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (power_square z M R B a b h)
    (rational_power M R a b h.andE₂.andE₂ h.andE₂.andE₁.andE₂) (ordered_exponentials z M R B a b h)

theorem upper_budget (p t z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    GaussianNamedRealOrderTransport.upperSlack (fstT (ap2 squareF p (squareData z B a b)))
      (RationalNonnegativePowers.power a b (two*R)) one (unit p) one t := by
  have order := GaussianNamedPositiveExponentialOrder.real_order_at _ _ _ _ p t (square_order z M R B a b h)
  have right := (congrFst (GaussianGammaCanonicalExponent.constant_at (Γ := Γ) t
    (GaussianHarmonicIntegerExponential.rationalPower a b (two*R)))).eqTrans
      ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
        (RationalNonnegativePowers.power_canonical a b (two*R) h.andE₂.andE₂.andE₁.andE₂)))
  exact RationalValueBounds.upper_congr (.eqRefl _) right (by ipra_ring) (.eqRefl _) order

theorem square_observation_upper (p z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    RationalValueBounds.upper (fstT (ap2 squareF p (squareData z B a b)))
      (RationalNonnegativePowers.power a b (two*R)) one (unit p) :=
  GaussianNamedRealOrderTransport.remove_upper_slack _ _ _ _ one
    (upper_budget p (GaussianNamedRealOrderTransport.precision (fstT (ap2 squareF p (squareData z B a b)))
      (RationalNonnegativePowers.power a b (two*R)) (unit p) one) z M R B a b h)

/-- `|point(s, z, B, a, b)|² ≤ (a/b)^(2R) + 2^-p` at the square clock `s` of `p`. -/
theorem power_squared_upper (p z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    RationalValueBounds.upper
      (GaussianRationalMetric.qnormSq
        (ap2 powerF (GaussianExponentialRealPart.squarePrecision powerF p (powerData z B a b)) (powerData z B a b)))
      (RationalNonnegativePowers.power a b (two*R)) one (unit p) :=
  RationalValueBounds.upper_congr (GaussianEulerUpperPowerCompatibility.actual_squared_norm_sample p z B a b)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (square_observation_upper p z M R B a b h)

/-! ### The norm bound at every clock -/

theorem cofinal_bound (t z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    bounded (observation (query t z B a b) z B a b) (numerator t R a b) (denominator t R b) :=
  GaussianSquaredNormUpper.bound_of_power_squared_upper _ a b R t h.andE₂.andE₂.andE₁.andE₂
    (power_squared_upper (t+t) z M R B a b h)

theorem original_to_cofinal (p t z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    distanceBounded (observation p z B a b) (observation (query t z B a b) z B a b)
      (unit p+unit t) (unit p*unit t) := by
  let s := query t z B a b
  have growth := GaussianExponentialReference.unit_monotone (query_later (Γ := Γ) t z B a b)
  have old := GaussianNameEquivalence.point_at powerF (powerData z B a b) p s
    (GaussianEulerIntegrandName.power_regular z B a b (.andI h.andE₁.andE₁ h.andE₂.andE₂.andE₁))
  have budget : Γ ⊢[PRAAx] le ((unit p+unit s)*(unit p*unit t)) ((unit p+unit t)*(unit p*unit s)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_right (unit p*unit s*unit t) (mul_le_mul_right (unit p*unit p) growth))
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ (unit_positive p) (unit_positive s))
    (GaussianRationalHorner.positive_product _ _ (unit_positive p) (unit_positive t)) budget old

theorem actual_sample_slack (p t z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    GaussianRationalSlackRemoval.slack (observation p z B a b) (numerator p R a b) (denominator p R b) two t := by
  have hb := h.andE₂.andE₂.andE₁.andE₂
  have den := denominator_positive t R b hb
  have metricden := GaussianRationalHorner.positive_product (Γ := Γ) _ _ (unit_positive p) (unit_positive t)
  have sum := GaussianRationalReciprocal.bounded_sum _ _ _ _ _ _ den metricden
    (cofinal_bound t z M R B a b h) (original_to_cofinal p t z M R B a b h)
  have e := GaussianRationalLinearProduct.add_sub_right (Γ := Γ) (observation (query t z B a b) z B a b)
    (observation p z B a b)
    (GaussianRadiusExponentialName.sample_canonical powerExponentF (powerRadius z B a b) p (powerExponentData z B a b))
  apply GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (GaussianRationalHorner.positive_product _ _ den metricden)
    (GaussianRationalHorner.positive_product _ _ (denominator_positive p R b hb) (unit_positive t)) _
    (bound_congr e (.eqRefl _) (.eqRefl _) sum)
  exact le_of_eq_add (d := zero) (by unfold numerator denominator unit; ipra_ring)

/-- **The power bound**: `|point(p, z, B, a, b)| ≤ (a^R 2^p + b^R)/(b^R 2^p)` under `capSource`. -/
theorem power_bound (p z M R B a b : PTm n) (h : Γ ⊢[PRAAx] capSource z M R B a b) : Γ ⊢[PRAAx]
    bounded (GaussianEulerPowerIncrement.point p z B a b) (pw a R*unit p+pw b R) (pw b R*unit p) :=
  GaussianRationalSlackRemoval.slack_removal_at _ _ _ two (denominator_positive p R b h.andE₂.andE₂.andE₁.andE₂)
    (actual_sample_slack p (GaussianRationalSlackRemoval.precision (observation p z B a b) (numerator p R a b)
      (denominator p R b) two) z M R B a b h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PowerCapOrder
