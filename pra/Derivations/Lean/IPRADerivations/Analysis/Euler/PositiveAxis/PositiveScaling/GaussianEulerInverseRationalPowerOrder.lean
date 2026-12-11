import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInverseRationalPower
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianRealExponentialCompactLower
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianScalarExponentialAxis
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianNonnegativePowerUpper
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope

/-! A powered comparison of exact rationals gives order for the original inverse power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerInverseRationalPowerOrder

open_ipra
open GaussianEulerPositiveScalingConstant (source exponentF exponentData radius inverseF inverseData
  inverse_exponent_at inverse_input inverse_regular)
open GaussianEulerInverseRationalPower (sample powerClock scheduled_sample_power)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_power radius_represents)
open GaussianRationalHorner (canonical canonical_unique ofGaussian_canonical represents_congr positive_product)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalReciprocal (power)
open GaussianNameRingLaws (negativeData negativeF negative_canonical)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (point_at_later)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open RationalGaussianEmbedding (axis axis_congr axis_add axis_negative axis_multiply canonical_axis_roundtrip)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper upper_congr upper_order_left upper_order_right upper_of_radius upper_mono_den
  upper_triangle_same radius_symmetric)
open GaussianNonnegativePowerUpper (radius_real_represents radius_power_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem real_exponent_at (p e f a b : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    let x := negativeData (exponentData (radiusNumerator e) f a b)
    Γ ⊢[PRAAx] canonical (ap2 (negativeF exponentF) p x) ⋏ axis (ap2 (negativeF exponentF) p x) := by
  intro x
  let q := radiusPoint e f
  let k := GaussianEulerPositiveScalingConstant.exponentClock
    (GaussianFastValueCut.exponent (one+one) p) (radiusNumerator e) f a b
  let s := GaussianPositiveRationalLogarithm.sample k a b
  let powerArgument := qsub GaussianRationalHorner.qzero (GaussianRationalHorner.qmul q s)
  have hq := (GaussianPositiveExponentialTermBound.actual_positive_fraction e f hf).andE₁
  have hs := GaussianPositiveRationalLogarithm.sample_axis (Γ := Γ) k a b
  have haxis : Γ ⊢[PRAAx] axis powerArgument :=
    axis_add _ _ RationalGaussianEmbedding.axis_zero (axis_negative _ (axis_multiply _ _ hq hs))
  have read : Γ ⊢[PRAAx] ap2 (negativeF exponentF) p x ≐ powerArgument :=
    (inverse_exponent_at p (radiusNumerator e) f a b).eqTrans
      (GaussianExponentialReference.recode_fixed _ (qsub_canonical _ _))
  exact .andI (negative_canonical _ _ _) (axis_congr read.eqSymm haxis)

private theorem real_exponent (e f a b : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] realSamples (negativeF exponentF) (negativeData (exponentData (radiusNumerator e) f a b)) := by
  ipra_enter with [positiveDenominator := hf]
  simpa only [realSamples, Syn.shift, GaussianNameRingLaws.subst_negativeData,
    GaussianEulerPositiveScalingConstant.subst_exponentData, GaussianDominantPairAlgebra.subst_radiusNumerator] using
    real_exponent_at (var 0) (Syn.shift e) (Syn.shift f) (Syn.shift a) (Syn.shift b) positiveDenominator

private theorem real_sample (p e f a b : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] canonical (sample p e f a b) ⋏ axis (sample p e f a b) := by
  let z := radiusNumerator e
  let R := radius z f a b
  let x := negativeData (exponentData z f a b)
  let F := negativeF exponentF
  let t := GaussianRadiusExponentialName.inputPrecision R p
  have read := GaussianRadiusExponentialName.sample_at (Γ := Γ) F R p x
  exact .andI (GaussianRadiusExponentialName.sample_canonical F R p x)
    (axis_congr read.eqSymm (GaussianScalarExponentialAxis.scalar_sum_axis _ _
      (real_exponent_at t e f a b hf).andE₂))

private theorem sign_from_lower (s M U : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (funded : Γ ⊢[PRAAx] le M U)
    (h : Γ ⊢[PRAAx] upper (GaussianEuclideanDistanceName.fraction one M) s one U) :
    Γ ⊢[PRAAx] sign s := by
  let z := numeratorOf s
  let D := denominatorOf s
  let left := RationalRepresentedUpper.left (ZT.ofNat one) D U
  let right := RationalRepresentedUpper.right z M D one U
  have cmp := RationalRepresentedUpper.to_signed _ _ (ZT.ofNat one) z M D one U
    (GaussianEuclideanDistanceName.fraction_represents one M hM) (RationalRepresentations.represents_self s) h
  have eq := zle_toZ cmp
  have budget := natEq (eq_add_of_le funded)
  have hh := le_trans hM funded
  unfold sign
  apply Common.mul_cancel_le (positive_product M U hM hh)
  apply le_of_eq_add (d := PolynomialBisection.slack left right + monus U M*D)
  apply deriveNat
  dsimp only [left, right, RationalRepresentedUpper.left, RationalRepresentedUpper.right] at eq ⊢
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eq
  rw [toZ_def] at eq
  dsimp only [z, D, PolynomialBisection.slack]
  ipra_simps
  linear_combination -eq + 𝔞 (denominatorOf s)*budget

private theorem sample_fraction (p e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b)
    (budget : Γ ⊢[PRAAx] le (pw (num 3) (radius (radiusNumerator e) f a b)) (unit p)) :
    let q := sample p e f a b
    Γ ⊢[PRAAx] q ≐ radiusPoint (numerator (fstT q)) (denominatorOf (fstT q)) := by
  intro q
  let z := radiusNumerator e
  let R := radius z f a b
  let x := negativeData (exponentData z f a b)
  let F := negativeF exponentF
  let A := numerator (fstT q)
  let B := denominatorOf (fstT q)
  have positiveM := pw_one_le (by ipra_le 2 : Γ ⊢[PRAAx] le one (num 3)) R
  have lower := GaussianRealExponentialCompactLower.original_observation_lower F p R x
    (inverse_input z f a b h) (real_exponent e f a b h.andE₁)
  have hs := sign_from_lower (fstT q) (pw (num 3) R) (unit p) positiveM budget lower
  have re := real_sample p e f a b h.andE₁
  have raw := RationalGaussianEmbedding.embed_from_representation _ _ _ (natural_representation (fstT q) hs)
  have read := represents_congr (canonical_axis_roundtrip q re.andE₁ re.andE₂)
    (GaussianRootAlgebra.equal_refl _) (.eqRefl _) raw
  have hB := RationalArgmin.denominator_positive (Γ := Γ) (fstT q)
  exact canonical_unique q (radiusPoint A B) (radiusNumerator A) B re.andE₁
    (ofGaussian_canonical _ _ hB) hB read (radius_represents A B hB)

private abbrev comparisonPrecision (p e f a b : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (pw (num 3) (radius (radiusNumerator e) f a b)) p

private theorem comparison_fraction (p e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b) :
    let s := comparisonPrecision p e f a b
    let t := powerClock s e f a b
    let q := sample t e f a b
    Γ ⊢[PRAAx] le p s ⋏ le s t ⋏
      (q ≐ radiusPoint (numerator (fstT q)) (denominatorOf (fstT q))) := by
  intro s t q
  let M := pw (num 3) (radius (radiusNumerator e) f a b)
  have hs : Γ ⊢[PRAAx] le p s := le_add_right _ _
  have st : Γ ⊢[PRAAx] le s t := by
    have hsMul : Γ ⊢[PRAAx] le s (f*s) :=
      le_congr (one_mul s) (.eqRefl _) (mul_le_mul_right s h.andE₁)
    exact le_trans hsMul (le_add_right _ _)
  have budget := le_trans (le_congr (Common.mul_one_right M) (.eqRefl _)
    (mul_le_mul_left M (unit_positive p))) (GaussianFastValueCut.query_budget (Γ := Γ) M p)
  have sufficient := le_trans budget (GaussianExponentialReference.unit_monotone st)
  exact .andI hs (.andI st (sample_fraction t e f a b h sufficient))

private theorem order_envelope_at (p A B e f a b : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] source f a b)
    (clear : Γ ⊢[PRAAx] le (pw A f*pw a e) (pw B f*pw b e)) :
    Γ ⊢[PRAAx] upper (fstT (radiusPoint A B)) (fstT (sample p e f a b)) (num 3) (unit p) := by
  let s := comparisonPrecision p e f a b
  let t := powerClock s e f a b
  let q := sample t e f a b
  let C := numerator (fstT q)
  let D := denominatorOf (fstT q)
  ipra_rcases (comparison_fraction p e f a b h) as ⟨hs, st, qEq⟩
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT q)
  have exactLeft : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (power (radiusPoint A B) f))
      (fstT (radiusPoint (pw b e) (pw a e))) := by
    apply RationalArgmin.rationalLE_congr (congrFst (radius_power A B f hB)).eqSymm (.eqRefl _)
    exact GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _
      (pw_one_le hB f) (pw_one_le h.andE₂.andE₁ e)
      (radius_real_represents _ _ (pw_one_le hB f)) (radius_real_represents _ _ (pw_one_le h.andE₂.andE₁ e))
      (le_congr (mul_comm _ _) (mul_comm _ _) clear)
  have radiusOrder := scalar_coordinate_distance _ _ _ _ (pw_one_le (unit_positive s) f)
    (scheduled_sample_power s e f a b h)
  have powered := upper_order_left _ _ _ _ _ exactLeft
    (upper_of_radius _ _ _ _ (RationalValueBounds.radius_symmetric _ _ _ _ radiusOrder))
  have powerEq := congrFst (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl f) qEq)
  have pulled := radius_power_upper A B C D f one (unit s) hB hD h.andE₁
    (upper_congr (.eqRefl _) powerEq (pw_base_one f).eqSymm (.eqRefl _) powered)
  have coarsened := upper_mono_den (unit_positive s) (GaussianExponentialReference.unit_monotone hs)
    (upper_congr (.eqRefl _) (congrFst qEq).eqSymm (.eqRefl _) (.eqRefl _) pulled)
  have gap := point_at_later inverseF (inverseData (radiusNumerator e) f a b) p t
    (inverse_regular _ _ _ _ h) (le_trans hs st)
  have retime := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ (unit_positive p) gap)
  exact upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (upper_triangle_same (unit_positive p) coarsened retime)

/-- If the positive integer powers of a rational lower bound are ordered
after clearing denominators, the lower bound holds against the unchanged
inverse-power name at both independent observation clocks. -/
theorem order_of_cleared (A B e f a b : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] source f a b)
    (clear : Γ ⊢[PRAAx] le (pw A f*pw a e) (pw B f*pw b e)) :
    Γ ⊢[PRAAx] realOrder constantF inverseF (radiusPoint A B) (inverseData (radiusNumerator e) f a b) := by
  apply GaussianNamedRealOrderEnvelope.order_from_envelope _ _ _ _ (num 3)
    (constant_regular _) (inverse_regular _ _ _ _ h)
  ipra_enter with [hB, h, clear]
  have read := order_envelope_at (var 0) (Syn.shift A) (Syn.shift B)
    (Syn.shift e) (Syn.shift f) (Syn.shift a) (Syn.shift b) hB h clear
  simpa only [GaussianNamedRealOrderEnvelope.envelope, Syn.shift, GaussianDominantPairAlgebra.subst_radiusPoint,
    GaussianDominantPairAlgebra.subst_radiusNumerator, GaussianEulerPositiveScalingConstant.subst_inverseData,
    GaussianCoefficientNameBounds.subst_unit, GaussianEulerInverseRationalPower.sample, PTm.subst_num] using
    upper_congr (congrFst (constant_at _ _)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) read

/-- A rational upper bound on the exact cleared power gives an upper
bound on the literal inverse sample with three units at its observation clock. -/
theorem upper_at_of_cleared (p A B e f a b : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] source f a b)
    (clear : Γ ⊢[PRAAx] le (pw B f*pw b e) (pw A f*pw a e)) :
    Γ ⊢[PRAAx] upper (fstT (sample p e f a b)) (fstT (radiusPoint A B)) (num 3) (unit p) := by
  let s := comparisonPrecision p e f a b
  let t := powerClock s e f a b
  let q := sample t e f a b
  let C := numerator (fstT q)
  let D := denominatorOf (fstT q)
  ipra_rcases (comparison_fraction p e f a b h) as ⟨hs, st, qEq⟩
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT q)
  have exactRight : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (radiusPoint (pw b e) (pw a e)))
      (fstT (power (radiusPoint A B) f)) := by
    apply RationalArgmin.rationalLE_congr (.eqRefl _) (congrFst (radius_power A B f hB)).eqSymm
    exact GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _
      (pw_one_le h.andE₂.andE₁ e) (pw_one_le hB f)
      (radius_real_represents _ _ (pw_one_le h.andE₂.andE₁ e)) (radius_real_represents _ _ (pw_one_le hB f))
      clear
  have radiusOrder := scalar_coordinate_distance _ _ _ _ (pw_one_le (unit_positive s) f)
    (scheduled_sample_power s e f a b h)
  have powered := upper_order_right _ _ _ _ _ (upper_of_radius _ _ _ _ radiusOrder) exactRight
  have powerEq := congrFst (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl f) qEq)
  have pulled := radius_power_upper C D A B f one (unit s) hD hB h.andE₁
    (upper_congr powerEq (.eqRefl _) (pw_base_one f).eqSymm (.eqRefl _) powered)
  have coarsened := upper_mono_den (unit_positive s) (GaussianExponentialReference.unit_monotone hs)
    (upper_congr (congrFst qEq).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) pulled)
  have gap := point_at_later inverseF (inverseData (radiusNumerator e) f a b) p t
    (inverse_regular _ _ _ _ h) (le_trans hs st)
  have retime := upper_of_radius _ _ _ _ (radius_symmetric _ _ _ _
    (scalar_coordinate_distance _ _ _ _ (unit_positive p) gap))
  exact upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (upper_triangle_same (unit_positive p) retime coarsened)

/-- The original inverse-power name lies below a rational upper bound
when the reverse cleared power inequality holds. -/
theorem upper_order_of_cleared (A B e f a b : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] source f a b)
    (clear : Γ ⊢[PRAAx] le (pw B f*pw b e) (pw A f*pw a e)) :
    Γ ⊢[PRAAx] realOrder inverseF constantF (inverseData (radiusNumerator e) f a b) (radiusPoint A B) := by
  apply GaussianNamedRealOrderEnvelope.order_from_envelope _ _ _ _ (num 3)
    (inverse_regular _ _ _ _ h) (constant_regular _)
  ipra_enter with [hB, h, clear]
  have read := upper_at_of_cleared (var 0) (Syn.shift A) (Syn.shift B)
    (Syn.shift e) (Syn.shift f) (Syn.shift a) (Syn.shift b) hB h clear
  simpa only [GaussianNamedRealOrderEnvelope.envelope, Syn.shift, GaussianDominantPairAlgebra.subst_radiusPoint,
    GaussianDominantPairAlgebra.subst_radiusNumerator, GaussianEulerPositiveScalingConstant.subst_inverseData,
    GaussianCoefficientNameBounds.subst_unit, GaussianEulerInverseRationalPower.sample, PTm.subst_num] using
    upper_congr (.eqRefl _) (congrFst (constant_at _ _)).eqSymm (.eqRefl _) (.eqRefl _) read

#print axioms order_of_cleared
#print axioms upper_at_of_cleared
#print axioms upper_order_of_cleared

end LeanProofs.IPRA.Analysis.GaussianEulerInverseRationalPowerOrder
