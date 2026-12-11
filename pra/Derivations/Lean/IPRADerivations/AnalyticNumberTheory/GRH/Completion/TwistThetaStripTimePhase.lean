import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPhase
import IPRADerivations.Analysis.Euler.PositiveAxis.UpperBounds.GaussianEulerUpperPowerCompatibility
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialInverse
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalNormTransfer
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! The original sampled time power can be contracted to the unit disk
whenever its logarithmic exponent is nonpositive. This treats both
time regions of the mollifier strip. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripTimePhase

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re scale oneCode)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (coefficient coefficient_represents powerF powerData power_regular)
open GaussianEulerUpperPowerCoefficients
  (amplification realMultiplier real_multiplier_axis real_multiplier_bound real_multiplier_scalar
    nonnegative_of_zero_order harmonic_sample_nonnegative)
open GaussianEulerUpperPowerOrder (inputF expF product_real_samples)
open GaussianEulerUpperPowerCompatibility
  (squareF squareData original_power_square_of_input actual_squared_norm_sample)
open GaussianHarmonicLogarithmName (nameF)
open GaussianNameRingLaws (zeroF oneF zero_at one_at)
open GaussianNamedPositiveExponentialOrder (sampleOrder realOrder real_order_at)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded squaredTolerance squared_tolerance_represents)
open GaussianRationalReciprocal (qone bound_congr bounded_product)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianSignedNameExponentialOrder (realSamples original_signed_name_order)
open PolynomialBisection (zle_add zle_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalValueBounds (upper upper_congr)
open TwistThetaRightPhase (rawPhase phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem translate_le (z B : PTm n) (h : Γ ⊢[PRAAx] zle (re z) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] zle (re (GaussianRootAlgebra.sub z (scale B oneCode))) (ZT.ofNat zero) := by
  have shift := zle_add h (zle_of_toZ (u := -ZT.ofNat B) (v := -ZT.ofNat B) zero (by ipra_simps <;> ring))
  refine zle_congr ?_ ?_ shift
  · simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one,
      ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, mul_one, sub_eq_add_neg]
  · simp [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero]

private theorem translate_ge (z B : PTm n) (h : Γ ⊢[PRAAx] zle (ZT.ofNat B) (re z)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (re (GaussianRootAlgebra.sub z (scale B oneCode))) := by
  have shift := zle_add h (zle_of_toZ (u := -ZT.ofNat B) (v := -ZT.ofNat B) zero (by ipra_simps <;> ring))
  refine zle_congr ?_ ?_ shift
  · simp [ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_zero]
  · simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one,
      ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat, mul_one, sub_eq_add_neg]

private theorem multiplier_nonpositive (z B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] zle (re z) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (realMultiplier z B)) (natCode zero) := by
  let u := re (GaussianRootAlgebra.sub z (scale B oneCode))
  have c := translate_le z B h
  have order := RationalArithmetic.order_of_representations _ _ u (ZT.ofNat zero) B one
    (coefficient_represents z B hB).andE₁ (natCode_represents zero) hB (le_refl one)
    (zle_congr (by change ZT.toZ Γ u = ZT.toZ Γ (u * ZT.ofNat one); simp [ZT.toZ_mul, ZT.toZ_ofNat])
      (by simp [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero]) c)
  have sum := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ order order
  exact rationalLE_congr (real_multiplier_scalar z B).eqSymm
    ((GaussianRationalSyntheticBounds.natCode_add zero zero).eqTrans
      (GaussianPositiveExponentialMajorant.natCode_congr (zero_add zero))) sum

private theorem multiplier_nonnegative (z B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] zle (ZT.ofNat B) (re z)) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (fstT (realMultiplier z B)) := by
  let u := re (GaussianRootAlgebra.sub z (scale B oneCode))
  have c := translate_ge z B h
  have order := RationalArithmetic.order_of_representations _ _ (ZT.ofNat zero) u one B
    (natCode_represents zero) (coefficient_represents z B hB).andE₁ (le_refl one) hB
    (zle_congr (by simp [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero])
      (by change ZT.toZ Γ u = ZT.toZ Γ (u * ZT.ofNat one); simp [ZT.toZ_mul, ZT.toZ_ofNat]) c)
  have sum := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ order order
  exact rationalLE_congr ((GaussianRationalSyntheticBounds.natCode_add zero zero).eqTrans
      (GaussianPositiveExponentialMajorant.natCode_congr (zero_add zero)))
    (real_multiplier_scalar z B).eqSymm sum

private theorem scalar_zero_product (x : PTm n) (hx : Γ ⊢[PRAAx] RationalGaussianEmbedding.axis x) :
    Γ ⊢[PRAAx] RationalArithmetic.multiply (natCode zero) (fstT x) ≐ natCode zero := by
  have read : Γ ⊢[PRAAx] fstT qzero ≐ natCode zero := RationalGaussianRealPart.real_zero
  exact (RationalAlgebra.multiply_congr read.eqSymm (.eqRefl _)).eqTrans
    ((GaussianPositiveExponentialProduct.real_product qzero x hx).eqSymm.eqTrans
      ((congrFst (GaussianRationalSyntheticDivision.qmul_zero_left x)).eqTrans read))

private def harmonicData (M z B a b : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data M (realMultiplier z B) (GaussianHarmonicLogarithmName.data a b)

ipra_subst harmonicData [GaussianEulerUpperPowerCoefficients.subst_realMultiplier,
  GaussianHarmonicLogarithmName.subst_data, GaussianBoundedConstantProductName.subst_data]

private theorem exponent_order (p M z B a b : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (sign : Γ ⊢[PRAAx] (zle (re z) (ZT.ofNat B) ⋏ le b a) ⋎ (zle (ZT.ofNat B) (re z) ⋏ le a b)) :
    Γ ⊢[PRAAx] rationalLE (fstT (ap2 inputF p (harmonicData M z B a b))) (natCode zero) := by
  let s := GaussianBoundedConstantProductName.clock p M
  let l := GaussianHarmonicLogarithmName.sample s a b
  let c := realMultiplier z B
  have lr := (GaussianHarmonicLogarithmName.sample_real (Γ := Γ) s a b).andE₂
  have axis := real_multiplier_axis (Γ := Γ) z B
  have read := congrFst (GaussianBoundedConstantProductName.sample_at (Γ := Γ) nameF p M c
    (GaussianHarmonicLogarithmName.data a b))
  ipra_rcases sign as high | low with [hB, lr, axis, read]
  · have left := read.eqTrans ((GaussianPositiveExponentialProduct.real_product c l lr).eqTrans
      (RationalAlgebra.multiply_commutative _ _))
    have order := RationalArithmetic.multiply_monotone (fstT l) (fstT c) (natCode zero)
      (harmonic_sample_nonnegative s a b high.andE₂).andE₂
      (multiplier_nonpositive z B hB high.andE₁)
    have right := (RationalAlgebra.multiply_commutative _ _).eqTrans (scalar_zero_product l lr)
    exact rationalLE_congr left.eqSymm right order
  · have left := read.eqTrans (GaussianPositiveExponentialProduct.real_product c l lr)
    have negative := GaussianHarmonicLogarithmName.below_one_samples a b low.andE₂
    have order := GaussianNamedPositiveExponentialOrder.order_at nameF GaussianGammaCanonicalExponent.constantF
      (GaussianHarmonicLogarithmName.data a b) qzero s negative
    have scalar := rationalLE_congr (.eqRefl _) ((congrFst (GaussianGammaCanonicalExponent.constant_at s qzero)).eqTrans
      RationalGaussianRealPart.real_zero) order
    have product := RationalArithmetic.multiply_monotone (fstT c) (fstT l) (natCode zero)
      (nonnegative_of_zero_order _ (multiplier_nonnegative z B hB low.andE₁)) scalar
    have right := (RationalAlgebra.multiply_commutative _ _).eqTrans (scalar_zero_product c axis)
    exact rationalLE_congr left.eqSymm right product

private theorem square_order (z R B a b : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source z R B)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (sign : Γ ⊢[PRAAx] (zle (re z) (ZT.ofNat B) ⋏ le b a) ⋎ (zle (ZT.ofNat B) (re z) ⋏ le a b)) :
    Γ ⊢[PRAAx] realOrder squareF oneF (squareData z B a b) (zero : PTm n) := by
  let M := amplification R
  let x := harmonicData M z B a b
  let U := GaussianNameBounds.U inputF x
  have hM := real_multiplier_bound z R B hR
  have hc := GaussianBoundedConstantProductName.name_regular (Γ := Γ) nameF M (realMultiplier z B)
    (GaussianHarmonicLogarithmName.data a b) (.andI (GaussianHarmonicLogarithmName.name_regular a b hs.andE₂) hM)
  have inp := GaussianGammaFiniteApproximantName.exponential_input inputF x hc
  have eq := original_power_square_of_input z B a b M U hs hM inp
  have zeroReal : Γ ⊢[PRAAx] realSamples zeroF (zero : PTm n) := by
    ipra_enter
    have read := GaussianNameRingLaws.zero_at (Γ := Γ.map Fm.shift) (var 0) zero
    exact .andI (GaussianRationalHorner.canonical_congr read GaussianRationalSyntheticDivision.qzero_canonical)
      (RationalGaussianEmbedding.axis_congr read.eqSymm RationalGaussianEmbedding.axis_zero)
  have sample : Γ ⊢[PRAAx] sampleOrder inputF zeroF x zero := by
    unfold sampleOrder
    ipra_enter with [hB := hs.andE₁, sign]
      using [M,x,GaussianEulerUpperPowerCoefficients.subst_amplification,subst_harmonicData,
        ComplexLogarithmRemainder.subst_re]
    have e := (congrFst (GaussianNameRingLaws.zero_at (Γ := Γ.map Fm.shift) (var 0) zero)).eqTrans
      RationalGaussianRealPart.real_zero
    exact rationalLE_congr (.eqRefl _) e.eqSymm
      (exponent_order (var 0) (amplification (Syn.shift R)) (Syn.shift z) (Syn.shift B)
        (Syn.shift a) (Syn.shift b) hB sign)
  have real : Γ ⊢[PRAAx] realSamples inputF x :=
    product_real_samples M (realMultiplier z B) a b (real_multiplier_axis z B)
  let y := GaussianRadiusExponentialName.data U (zero : PTm n)
  let namedZero := GaussianRadiusExponentialName.nameF zeroF
  have order : Γ ⊢[PRAAx] realOrder expF namedZero (GaussianRadiusExponentialName.data U x) y :=
    original_signed_name_order inputF zeroF U x zero inp (GaussianExponentialInverse.zero_input U zero)
      real zeroReal sample
  exact GaussianNamedRealOrderTransport.transport squareF expF namedZero oneF (squareData z B a b)
    (GaussianRadiusExponentialName.data U x) y zero eq (GaussianExponentialInverse.zero_exponential_cross U zero) order

private theorem one_scalar : Γ ⊢[PRAAx] fstT (qone : PTm n) ≐ squaredTolerance one one := by
  have e : Γ ⊢[PRAAx] fstT (qone : PTm n) ≐ natCode one :=
    ((congrFst RationalGaussianEmbedding.embed_one).eqSymm.eqTrans (fst_pair _ _)).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one)))
  apply e.eqTrans
  unfold natCode squaredTolerance
  ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with
    [(Common.mul_one_right (Γ := Γ) one).eqSymm, (Common.mul_one_right (Γ := Γ) one).eqSymm]

/-- In each time region, observe the unchanged power and pay for moving from
its cofinal squared-norm clock to the requested clock. -/
theorem raw_phase_bound (p z R B a b : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source z R B)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (sign : Γ ⊢[PRAAx] (zle (re z) (ZT.ofNat B) ⋏ le b a) ⋎ (zle (ZT.ofNat B) (re z) ⋏ le a b)) :
    Γ ⊢[PRAAx] bounded (rawPhase p z B a b) (unit p+num 8) (unit p) := by
  let H := succ (p+p)
  let x := powerData z B a b
  let k := GaussianExponentialRealPart.squarePrecision powerF H x
  have hsquare := real_order_at squareF oneF (squareData z B a b) zero H H (square_order z R B a b hR hs sign)
  have hH := unit_positive (Γ := Γ) H
  have hU := unit_positive (Γ := Γ) p
  have bit : Γ ⊢[PRAAx] unit H ≐ two*unit (p+p) :=
    (pw_succ two (p+p)).eqTrans (mul_comm _ _)
  have pay : Γ ⊢[PRAAx] le ((unit H+unit H)*unit (p+p)) (one*(unit H*unit H)) := by
    apply le_of_eq_add (d := zero)
    apply deriveNat
    have eq := natEq bit
    ipra_simps
    rw [eq]
    ring
  have small := RationalValueBounds.upper_mono _ _ _ _ _ _ (positive_product _ _ hH hH) hsquare pay
  have upperAt := upper_congr (actual_squared_norm_sample H z B a b)
    ((congrFst (one_at H zero)).eqTrans one_scalar) (.eqRefl _) (.eqRefl _) small
  have atLarge := GaussianSquaredNormUpper.bound_of_dyadic_squared_upper (ap2 powerF k x)
    (squaredTolerance one one) one one p (le_refl one) (squared_tolerance_represents one one (le_refl one)) upperAt
  have late : Γ ⊢[PRAAx] le p k := le_trans (le_trans (le_add_right p p) (le_succ_self (p+p)))
    (GaussianEulerVerticalNormTransfer.square_clock_later powerF H x)
  have dist := GaussianNameEquivalence.point_at_later powerF x p k (power_regular z B a b hs) late
  have normalized := bound_congr (.eqRefl _) (congrAdd (one_mul (unit p)) (.eqRefl one))
    (one_mul (unit p)) atLarge
  have cap := norm_from_distance_same hU (distance_symmetric _ _ _ _ hU dist) normalized
  have radiusOrder : Γ ⊢[PRAAx] le ((two+(unit p+one))*unit p) ((unit p+num 8)*unit p) := by
    ipra_le!
  exact bounded_radius_mono _ _ _ _ _ hU hU radiusOrder cap

/-- Unit contraction of the original time-power observation in either half of
its strip, with the same displacement budget as the right-edge phase. -/
theorem phase_bounds (p z R B a b : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source z R B)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b)
    (sign : Γ ⊢[PRAAx] (zle (re z) (ZT.ofNat B) ⋏ le b a) ⋎ (zle (ZT.ofNat B) (re z) ⋏ le a b)) :
    Γ ⊢[PRAAx] bounded (phase p z B a b) one one ⋏
      distanceBounded (rawPhase p z B a b) (phase p z B a b) (num 8) (unit p) :=
  TwistThetaRightPhase.phase_bounds_of_raw_bound p z B a b (raw_phase_bound p z R B a b hR hs sign)

#print axioms phase_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripTimePhase
