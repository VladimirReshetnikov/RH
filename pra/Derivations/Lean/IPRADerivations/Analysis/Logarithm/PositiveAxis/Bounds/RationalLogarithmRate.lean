import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianExponentialCeilingLogarithm
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialRealOrder
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmProduct
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.Analysis.Logarithm.PositiveAxis.NamedValues.GaussianNamedPositiveLogarithmScale
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScaleOrder
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianRobinIntegerExponential
import IPRADerivations.Analysis.SpecialFunctions.LambertW.GaussianRobinLowerDecomposition
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianNamedBoundedProductObservation
import IPRADerivations.Foundations.GapDecision

/-!
# General rational-rate logarithm calculus, finite-product log sums, and dyadic artanh enclosures

Provides general iPRA logarithm/exponential ceiling calculus outside `GRH/`:

1. **Rational-rate ceiling and `under` calculus** (`capRadius`, `ceilingLogCost`, `ceilingClock`,
   `numerator`, `denominator`, `top`, `bottom`, `under`, `paid`, `ceiling`, `below`,
   `exact_fraction`, `fits`, `rate_order`, `under_of_ceiling`, `under_weaken`, `product`, `power`,
   `change_scale`, `rational_under`, `paid_ceiling_logarithm_order`,
   `rational_logarithm_power_order`, `rational_logarithm_product`).
2. **Finite-product logarithm sum rule (`rh_global.tex` line 82)**:
   `under_congr`, `under_one`, `under_mono`, `under_natProd`, and `under_natProd_weaken` derive
   `D·log((∏_{i<m} c_i) / (∏_{i<m} g_i)) ≤ ∑_{i<m} a_i` from per-term `under` bounds by a
   quantifier-free induction at fixed observation precision.
3. **Binary-range-reduced artanh logarithm enclosure (`rh_global.tex` lines 84–89)**:
   connects `RobinLogInterval` (`eb`, `loN`/`loD`, `hiN`/`hiD`) directly to
   `GaussianPositiveRationalLogarithm.logF` (`robin_log_cross`, `robin_log_upper`, `robin_log_lower`,
   `under_of_robin_ge_one`, `under_of_robin_le_one`, `under_of_robin_enclosure`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogName
  (Nz Dz Un Ud NF Nz_congr Dz_congr Dz_pos Ud_pos frac_trans log_name)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogInterval
  (eb Bt dt st Wt c3 c8 st_sq one_le_Bt st_pos Wt_pos c3_pos c8_pos c3_sq loN loD hiN hiD loD_pos hiD_pos frac_sum)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDelayedExponentialLogSource (compactFloor subst_compactFloor)
open GaussianEuclideanDistanceName (fraction_represents pointCN)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianExponentialCeilingLogarithm
  (exponential_ceiling_logarithm_distance subst_ceilingNumerator subst_ceilingDenominator)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianHarmonicLogarithmName (clock)
open GaussianNameArithmetic (addF addData multiplyF multiplyData add_fast multiply_fast add_equivalent)
open GaussianNameBounds (U subst_U)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_to_diagonal)
open GaussianNameRingLaws (add_sample_error multiply_sample_error add_associative add_zero zero_at zero_fast)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator exponential_ceiling_order)
open GaussianNamedInverseRate (rateNumerator rateDenominator denominator_positive)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at order_at scalar_coordinate_distance)
open GaussianNamedPositiveLogarithmScale (exact_rational_axis sum_axis)
open GaussianNamedRealOrderEnvelope (order_from_envelope)
open GaussianNamedRealOrderTransport (precision upperSlack remove_upper_slack transport)
open GaussianPositiveRationalLogarithm
  (logF expF expData data source radius sample fraction scalar_represents exponential_input
    exponential_fraction exponential_regular subst_data subst_source subst_sample)
open GaussianPositiveRationalLogarithmOrder (logarithm_order)
open GaussianPositiveRationalLogarithmProperness (original_logarithm_proper)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner
  (ofGaussian ofGaussian_represents ofGaussian_canonical qadd qmul qzero
    positive_product canonical_unique represents_congr qadd_canonical qmul_canonical qadd_represents qmul_represents)
open GaussianRationalMetric (bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalNaturalScale (naturalPoint natScale natural_point_represents natScale_as_product)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianRationalSyntheticDivision (qone rescale_to qadd_congr qmul_congr)
open GaussianRealExponentialPositiveRepresentative (originalData)
open GaussianRealNameExponentialInjectivity (axisSamples independent_radii_injective)
open GaussianRobinLogRangeReduction (quotient original_binary_component original_base_component)
open GaussianRobinOddExponential (oddF odd_input)
open GaussianRobinOddLogarithmName (inputs stored point_at subst_inputs subst_source)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale re_one im_one re_mul im_mul re_add im_add)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianSignedRealExponentialOrder (original_signed_exponential_order)
open GaussianStirlingMultiplicativeBoundsLog (constant_order)
open RationalArgmin (rationalEq rationalLE rationalLE_congr denominator_positive transitive eq_le)
open RationalArithmetic (add multiply add_guard multiply_guard)
open RationalGaussianEmbedding (embed embed_add embed_multiply embed_congr embed_axis embed_zero subst_embed scalarZero)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalPrimeValuation (nonzero)
open RationalRepresentations (represents_add represents_multiply)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds
  (upper upper_of_radius upper_of_order upper_congr upper_mono upper_triangle
    upper_triangle_same upper_two_errors_same order_of_upper_zero upper_order_left upper_order_right crossLeft)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)
local notation "logData" => GaussianPositiveRationalLogarithm.data
local notation "scalarExpF" => GaussianSignedRealExponentialOrder.expF

/-! ## Section 1: Extracted Rational-Rate Ceiling and `under` Calculus -/

def capRadius (D : PTm n) (a : ZT n) : PTm n :=
  U constantF (embed (normalize a D))

def ceilingLogCost (D : PTm n) (a : ZT n) : PTm n :=
  compactFloor (capRadius D a) * two + num 4

def ceilingClock (D : PTm n) (a : ZT n) : PTm n :=
  binaryLength (ceilingLogCost D a * D)

def numerator (D p : PTm n) (v : ZT n) : PTm n :=
  let x := embed (normalize v D)
  ceilingNumerator constantF (U constantF x) x p

def denominator (D p : PTm n) (v : ZT n) : PTm n :=
  let x := embed (normalize v D)
  ceilingDenominator constantF (U constantF x) x p

def top (D : PTm n) (a : ZT n) : PTm n :=
  numerator D (ceilingClock D a) a

def bottom (D : PTm n) (a : ZT n) : PTm n :=
  denominator D (ceilingClock D a) a

def under (A B D : PTm n) (a : ZT n) : Fm PTm n :=
  source A B ⋏ realOrder logF constantF (logData A B) (embed (normalize a D))

ipra_subst capRadius [subst_U, subst_embed, subst_normalize]
ipra_subst ceilingLogCost [subst_compactFloor, subst_capRadius]
ipra_subst ceilingClock [subst_binaryLength, subst_ceilingLogCost]
ipra_subst numerator [subst_ceilingNumerator, subst_U, subst_embed, subst_normalize]
ipra_subst denominator [subst_ceilingDenominator, subst_U, subst_embed, subst_normalize]
ipra_subst top
ipra_subst bottom
ipra_subst under [GaussianNamedPositiveExponentialOrder.subst_realOrder]

theorem constant_real (a : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed a) := by
  refine .allI ?_
  let b := embed (Syn.shift a)
  have read := constant_at (Γ := Γ.map Fm.shift) (var 0) b
  simpa only [b, Syn.shift, subst_embed] using
    Prf.andI (GaussianRationalHorner.canonical_congr read (RationalGaussianEmbedding.embed_canonical _))
      (RationalGaussianEmbedding.axis_congr read.eqSymm (embed_axis _))

theorem normalize_add (D : PTm n) (a b : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] add (normalize a D) (normalize b D) ≐ normalize (a + b) D := by
  have h := represents_add _ _ _ _ _ _
    (normalize_preserves_value a D hD) (normalize_preserves_value b D hD)
  apply RationalFiniteSum.canonical_equal _ _ _ _ (D * D) D (add_guard _ _)
    (normalize_well_formed _ _ hD) h (normalize_preserves_value (a + b) D hD)
    (positive_product D D hD hD) hD
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

theorem constant_sum (D : PTm n) (a b : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] crossEquivalent (addF constantF constantF) constantF
      (addData (embed (normalize a D)) (embed (normalize b D))) (embed (normalize (a + b) D)) := by
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (add_fast _ _ _ _ (constant_regular _) (constant_regular _)) (constant_regular _)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let d := Syn.shift D
  let a' := a.subst (fun i => var i.succ)
  let b' := b.subst (fun i => var i.succ)
  let p : PTm (n + 1) := var 0
  let x := embed (normalize a' d)
  let y := embed (normalize b' d)
  let z := embed (normalize (a' + b') d)
  have read : Δ ⊢[PRAAx] ap2 (addF constantF constantF) p (addData x y) ≐ ap2 constantF p z :=
    (GaussianExponentialReference.add_sample constantF constantF x y p).eqTrans
      ((qadd_congr (constant_at _ _) (constant_at _ _)).eqTrans
        ((embed_add _ _).eqSymm.eqTrans
          ((embed_congr (normalize_add d a' b' (Order.shift_one_le hD))).eqTrans (constant_at _ z).eqSymm)))
  simpa only [Δ, x, y, z, d, a', b', p, GaussianNameConjugation.pointwiseEqual, Syn.shift,
    GaussianNameArithmetic.subst_addData, subst_embed, subst_normalize, ZT.subst_add] using read

private theorem normalize_add_payment (D E : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] add (normalize a D) (GaussianEuclideanDistanceName.fraction E D) ≐ normalize (a + ZT.ofNat E) D := by
  have h := represents_add _ _ _ _ _ _
    (normalize_preserves_value a D hD) (fraction_represents E D hD)
  apply RationalFiniteSum.canonical_equal _ _ _ _ (D * D) D (add_guard _ _)
    (normalize_well_formed _ _ hD) h (normalize_preserves_value (a + ZT.ofNat E) D hD)
    (positive_product _ _ hD hD) hD
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem normalize_natural_product (S D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (GaussianEuclideanDistanceName.fraction S one) (normalize a D) ≐ normalize (ZT.ofNat S * a) D := by
  have h := represents_multiply _ _ _ _ _ _
    (fraction_represents S one (le_refl one)) (normalize_preserves_value a D hD)
  apply RationalFiniteSum.canonical_equal _ _ _ _ (one * D) D (multiply_guard _ _)
    (normalize_well_formed _ _ hD) h (normalize_preserves_value (ZT.ofNat S * a) D hD)
    (positive_product _ _ (le_refl one) hD) hD
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem natural_constant_product (S D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNaturalScaleProductName.productF constantF) constantF
      (GaussianNaturalScaleProductName.productData constantF S (embed (normalize a D)))
      (embed (normalize (ZT.ofNat S * a) D)) := by
  let x := embed (normalize a D)
  let s := naturalPoint S
  have first := GaussianExponentialConstantPowers.constant_product (Γ := Γ) s x
  have scalar : Γ ⊢[PRAAx] embed (GaussianEuclideanDistanceName.fraction S one) ≐ s :=
    GaussianEulerDecayOrder.fraction_embedding S one (le_refl one)
  have read := (qmul_congr scalar.eqSymm (.eqRefl x)).eqTrans
    ((embed_multiply (GaussianEuclideanDistanceName.fraction S one) (normalize a D)).eqSymm.eqTrans
      (embed_congr (normalize_natural_product S D a hD)))
  exact cross_trans _ _ _ _ _ _ first (GaussianExponentialConstantPowers.constant_cross_congr _ _ read)

private theorem constant_scalar (t D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] fstT (ap2 constantF t (embed (normalize a D))) ≐ normalize a D :=
  (congrFst (constant_at _ _)).eqTrans ((fst_pair _ _).eqTrans
    (normalize_fixed_point _ (normalize_well_formed _ _ hD)))

private theorem fraction_multiply (a b c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (fraction a b) (fraction c d) ≐ fraction (a * c) (b * d) := by
  let u := ComplexLogarithmRemainder.scale a ComplexLogarithmRemainder.oneCode
  let v := ComplexLogarithmRemainder.scale c ComplexLogarithmRemainder.oneCode
  let w := ComplexLogarithmRemainder.scale (a * c) ComplexLogarithmRemainder.oneCode
  have denom := positive_product (Γ := Γ) b d hb hd
  have eq : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul u v) w := by
    apply equal_of_values <;>
      simp only [u, v, w, re_mul, im_mul, re_scale, im_scale, re_one, im_one] <;> ipra_simps <;> ring
  have prod := qmul_represents (fraction a b) (fraction c d) u v b d hb hd
    (ofGaussian_represents u b hb) (ofGaussian_represents v d hd)
  exact canonical_unique _ _ w (b * d) (qmul_canonical _ _) (ofGaussian_canonical _ _ denom) denom
    (represents_congr (.eqRefl _) eq (.eqRefl _) prod) (ofGaussian_represents w (b * d) denom)

theorem ordered (D : PTm n) (a v : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle a v) :
    Γ ⊢[PRAAx] rationalLE (normalize a D) (normalize v D) := by
  refine order_of_upper_zero (le_refl one)
    (RationalRepresentedUpper.from_signed _ _ _ _ _ _ _ _ hD hD
      (normalize_preserves_value _ _ hD) (normalize_preserves_value _ _ hD) ?_)
  unfold RationalRepresentedUpper.left RationalRepresentedUpper.right
  ipra_zle 𝔞 D * zsl h

theorem ceiling_clock_paid (D : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] le (ceilingLogCost D a * D) (one * unit (ceilingClock D a)) :=
  le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianRootSchedule.binary_length_correct _).andE₁

private theorem paid_ceiling_logarithm_at (D E p t : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hPay : Γ ⊢[PRAAx] le (ceilingLogCost D a * D) (E * unit p)) :
    let x := embed (normalize a D)
    let R := capRadius D a
    let Uc := ceilingNumerator constantF R x p
    let Vc := ceilingDenominator constantF R x p
    Γ ⊢[PRAAx] upper (fstT (ap2 logF t (logData Uc Vc)))
      (fstT (ap2 constantF t (embed (normalize (a + ZT.ofNat E) D)))) two (unit t) := by
  intro x R Uc Vc
  let b := normalize a D
  let s := fstT (ap2 logF t (logData Uc Vc))
  let M := ceilingLogCost D a
  let A := rateNumerator M (unit p) t t
  let B := rateDenominator (unit p) t t
  have hx := GaussianGammaFiniteApproximantName.exponential_input (Γ := Γ) constantF x (constant_regular x)
  have near := exponential_ceiling_logarithm_distance constantF R x p t t hx (constant_real b)
  have hB := denominator_positive _ t t (unit_positive (Γ := Γ) p)
  have projected := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ A B hB
    (distance_symmetric _ _ _ _ hB near))
  have plain : Γ ⊢[PRAAx] upper s b A B :=
    upper_congr (.eqRefl _) (constant_scalar t D a hD) (.eqRefl _) (.eqRefl _) projected
  have budget : Γ ⊢[PRAAx] le (A * (D * unit t)) ((E * unit t + two * D) * B) := by
    dsimp only [A, B, rateNumerator, rateDenominator]
    ipra_le (𝔞 (unit t) * 𝔞 (unit t) * 𝔞 (unit t)) * sl hPay
  have up := upper_mono _ _ _ _ _ _ hB plain budget
  have moved := GaussianNamedRationalCeiling.upper_after_adding_fraction s b E D two (unit t) hD up
  exact upper_congr (.eqRefl _)
    ((normalize_add_payment D E a hD).eqTrans (constant_scalar t D (a + ZT.ofNat E) hD).eqSymm)
    (.eqRefl _) (.eqRefl _) moved

theorem paid_ceiling_logarithm_order (D E p : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hPay : Γ ⊢[PRAAx] le (ceilingLogCost D a * D) (E * unit p)) :
    let x := embed (normalize a D)
    let R := capRadius D a
    let Uc := ceilingNumerator constantF R x p
    let Vc := ceilingDenominator constantF R x p
    Γ ⊢[PRAAx] source Uc Vc ⋏
      realOrder logF constantF (logData Uc Vc) (embed (normalize (a + ZT.ofNat E) D)) := by
  intro x R Uc Vc
  have hx := GaussianGammaFiniteApproximantName.exponential_input (Γ := Γ) constantF x (constant_regular x)
  have hs := (exponential_ceiling_order constantF R x p hx (constant_real (normalize a D))).andE₁
  refine .andI hs (order_from_envelope _ _ _ _ two
    (GaussianPositiveRationalLogarithm.name_regular _ _ hs) (constant_regular _) (.allI ?_))
  let Δ := Γ.map Fm.shift
  let d := Syn.shift D
  let e := Syn.shift E
  let P := Syn.shift p
  let v := a.subst (fun i => var i.succ)
  have budget : Δ ⊢[PRAAx] le (ceilingLogCost d v * d) (e * unit P) := by
    simpa only [Δ, d, e, P, v, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, subst_unit,
      subst_ceilingLogCost] using hPay.shift
  simpa only [Δ, d, e, P, v, x, R, Uc, Vc, Syn.shift, subst_capRadius, subst_ceilingNumerator,
    subst_ceilingDenominator, GaussianPositiveRationalLogarithm.subst_data, subst_embed,
    subst_normalize, ZT.subst_add, ZT.subst_ofNat, PTm.subst_succ, PTm.subst_zero]
    using paid_ceiling_logarithm_at d e P (var 0) v (Order.shift_one_le hD) budget

theorem rational_logarithm_power_order (Uc Vc S D : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] source Uc Vc)
    (h : Γ ⊢[PRAAx] realOrder logF constantF (logData Uc Vc) (embed (normalize a D))) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData (pw Uc S) (pw Vc S))
      (embed (normalize (ZT.ofNat S * a) D)) := by
  let F := GaussianHarmonicLogarithmName.nameF
  let x := logData Uc Vc
  let y := GaussianHarmonicLogarithmName.data Uc Vc
  let v := naturalPoint S
  let z := embed (normalize a D)
  have hg := GaussianHarmonicLogarithmPower.original_input Uc Vc hs
  have hx := GaussianPositiveRationalLogarithm.name_regular Uc Vc hs
  have hv := constant_regular (Γ := Γ) v
  have harmonic := GaussianHarmonicLogarithmName.cross_original Uc Vc hs
  have matching := GaussianGammaAdjacentCutoff.multiply_cross constantF constantF logF F v v x y hv hv hx hg.andE₁
    (cross_refl _ _ hv) harmonic
  have prod := GaussianNaturalScaleProductName.scale_product_cross F S S
    (GaussianHarmonicLogarithmPower.radius Uc Vc) y hg (le_refl S)
  have left := cross_trans _ _ _ _ _ _
    (GaussianHarmonicLogarithmPower.original_logarithm_power Uc Vc S hs) prod
  have middle := GaussianNamedNaturalScaleOrder.preserve_order logF constantF S x z hx (constant_regular z) h
  exact transport _ _ _ _ _ _ _ _
    (cross_trans _ _ _ _ _ _ left (cross_symm _ _ _ _ matching))
    (natural_constant_product S D a hD) middle

theorem rational_logarithm_product (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] source a b) (hc : Γ ⊢[PRAAx] source c d) :
    Γ ⊢[PRAAx] crossEquivalent logF (addF logF logF) (logData (a * c) (b * d))
      (addData (logData a b) (logData c d)) := by
  let x := logData a b
  let y := logData c d
  let z := logData (a * c) (b * d)
  let A := radius a b
  let B := radius c d
  let C := radius (a * c) (b * d)
  let R := A + B
  have hprod : Γ ⊢[PRAAx] source (a * c) (b * d) :=
    .andI (positive_product _ _ ha.andE₁ hc.andE₁) (positive_product _ _ ha.andE₂ hc.andE₂)
  have lhs := exponential_input a b ha
  have rhs := exponential_input c d hc
  have whole := exponential_input (a * c) (b * d) hprod
  have wl := GaussianExponentialRadiusIndependence.input_widen logF A R x lhs (le_add_right _ _)
  have wr := GaussianExponentialRadiusIndependence.input_widen logF B R y rhs (le_add_left _ _)
  have sumInput := GaussianExponentialReference.add_input logF logF R x y wl wr
  have prod := GaussianGammaFoldedApproximantBalance.exponential_product_equivalent logF logF (addF logF logF)
    A B (R + R) x y (addData x y) lhs rhs sumInput
    (cross_refl _ _ (add_fast _ _ _ _ lhs.andE₁ rhs.andE₁))
  have pair := GaussianGammaAdjacentCutoff.multiply_cross expF constantF expF constantF
    (expData a b) (fraction a b) (expData c d) (fraction c d)
    (exponential_regular a b ha) (constant_regular _) (exponential_regular c d hc) (constant_regular _)
    (exponential_fraction a b ha) (exponential_fraction c d hc)
  have constant := cross_trans _ _ _ _ _ _
    (GaussianGammaWeierstrassApproximant.constant_product_cross (Γ := Γ) (fraction a b) (fraction c d))
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (fraction_multiply a b c d ha.andE₂ hc.andE₂))
  have recover := cross_trans _ _ _ _ _ _ pair constant
  have joined := cross_trans _ _ _ _ _ _ (exponential_fraction (a * c) (b * d) hprod)
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ recover) prod)
  exact independent_radii_injective logF (addF logF logF) C (R + R) z
    (addData x y) whole sumInput (exact_rational_axis _ _) (sum_axis _ _ _ _
      (exact_rational_axis a b) (exact_rational_axis c d)) joined

theorem paid (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under (top D a) (bottom D a) D (a + ZT.ofNat one) :=
  paid_ceiling_logarithm_order D one _ a hD (ceiling_clock_paid D a)

theorem ceiling (D : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] realOrder scalarExpF constantF (originalData (normalize a D))
      (fraction (top D a) (bottom D a)) := by
  let x := embed (normalize a D)
  exact (exponential_ceiling_order constantF (capRadius D a) x (ceilingClock D a)
    (GaussianGammaFiniteApproximantName.exponential_input _ _ (constant_regular x))
    (constant_real _)).andE₂

theorem below (A B D : PTm n) (a : ZT n) (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] realOrder constantF scalarExpF (fraction A B) (originalData (normalize a D)) := by
  have real : Γ ⊢[PRAAx] realSamples logF (logData A B) := by
    ipra_enter
    simpa only [Syn.shift, subst_data, GaussianPositiveRationalLogarithm.sample] using Prf.andI
      (GaussianPositiveRationalLogarithm.sample_canonical (Γ := Γ.map Fm.shift)
        (var 0) (Syn.shift A) (Syn.shift B))
      (GaussianPositiveRationalLogarithm.sample_axis (var 0) (Syn.shift A) (Syn.shift B))
  let x := embed (normalize a D)
  have hx := GaussianGammaFiniteApproximantName.exponential_input (Γ := Γ) constantF x (constant_regular x)
  have e := GaussianNamedExponentialRealOrder.exponential_order logF constantF (radius A B)
    (capRadius D a) (logData A B) x (exponential_input _ _ h.andE₁) hx real (constant_real _) h.andE₂
  exact transport _ _ _ _ _ _ _ _
    (cross_symm _ _ _ _ (exponential_fraction A B h.andE₁))
    (cross_refl _ _ (GaussianRadiusExponentialName.name_regular _ _ _ hx)) e

theorem exact_fraction (A B C E : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] realOrder constantF constantF (fraction A B) (fraction C E)) :
    Γ ⊢[PRAAx] le (A * E) (C * B) := by
  let x := fraction A B
  let y := fraction C E
  let p := precision (fstT x) (fstT y) one two
  have near : Γ ⊢[PRAAx] upper (fstT x) (fstT y) two (unit p) :=
    upper_two_errors_same (unit_positive p) (upper_congr (congrFst (constant_at p x))
      (congrFst (constant_at p y)) (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p h))
  have slack : Γ ⊢[PRAAx] upperSlack (fstT x) (fstT y) zero one two p :=
    upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) near
  have ord := order_of_upper_zero (le_refl one) (remove_upper_slack _ _ _ _ _ slack)
  exact le_congr (mul_comm _ _) (.eqRefl _) (GaussianRationalMetric.comparison_to_cleared
    _ _ _ _ _ _ (scalar_represents A B hb) (scalar_represents C E he) ord)

theorem fits (A B D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] le (A * bottom D a) (top D a * B) :=
  exact_fraction _ _ _ _ h.andE₁.andE₂ (paid D a hD).andE₁.andE₂
    (order_trans _ _ _ _ _ _ (below _ _ _ _ h) (ceiling _ _))

theorem rate_order (A B D : PTm n) (v : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (src : Γ ⊢[PRAAx] source A B)
    (hbelow : Γ ⊢[PRAAx] le (A * bottom D v) (B * top D v)) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData A B) (embed (normalize (v + ZT.ofNat one) D)) := by
  have single := paid D v hD
  exact order_trans logF logF constantF _ _ _
    (logarithm_order A B _ _ src single.andE₁ hbelow)
    single.andE₂

theorem under_weaken {A B D : PTm n} {a b : ZT n} (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) (hab : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] under A B D b := by
  have scaled : Γ ⊢[PRAAx] zle (a * ZT.ofNat D) (b * ZT.ofNat D) := by
    ipra_zle 𝔞 D * zsl hab
  have cmp : Γ ⊢[PRAAx] rationalLE (normalize a D) (normalize b D) :=
    RationalArithmetic.order_of_representations _ _ a b D D (normalize_preserves_value _ _ hD)
      (normalize_preserves_value _ _ hD) hD hD scaled
  have read (c : ZT n) : Γ ⊢[PRAAx] fstT (embed (normalize c D)) ≐ normalize c D :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hD))
  exact .andI h.andE₁ (order_trans _ _ _ _ _ _ h.andE₂
    (constant_order _ _ (rationalLE_congr (read a).eqSymm (read b).eqSymm cmp)))

theorem under_of_ceiling (A B D : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hsrc : Γ ⊢[PRAAx] source A B)
    (h : Γ ⊢[PRAAx] le (A * bottom D (a - ZT.ofNat one)) (top D (a - ZT.ofNat one) * B)) :
    Γ ⊢[PRAAx] under A B D a := by
  have bound := rate_order A B D (a - ZT.ofNat one) hD hsrc (le_congr (.eqRefl _) (mul_comm _ _) h)
  exact under_weaken hD (.andI hsrc bound) (by ipra_zle 0)

theorem product {A B C E D : PTm n} {a b : ZT n} (hD : Γ ⊢[PRAAx] le one D)
    (left : Γ ⊢[PRAAx] under A B D a) (right : Γ ⊢[PRAAx] under C E D b) :
    Γ ⊢[PRAAx] under (A * C) (B * E) D (a + b) := by
  have both := GaussianGammaEulerRationalLogOrder.add_order _ _ _ _ _ _ _ _ left.andE₂ right.andE₂
  exact .andI (.andI (Common.one_le_mul _ _ left.andE₁.andE₁ right.andE₁.andE₁)
    (Common.one_le_mul _ _ left.andE₁.andE₂ right.andE₁.andE₂))
    (transport _ _ _ _ _ _ _ _ (rational_logarithm_product _ _ _ _ left.andE₁ right.andE₁)
      (constant_sum D a b hD) both)

theorem power {A B D : PTm n} {a : ZT n} (k : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] under (pw A k) (pw B k) D (ZT.ofNat k * a) :=
  .andI (GaussianHarmonicLogarithmPower.power_source A B k h.andE₁)
    (rational_logarithm_power_order A B k D a hD h.andE₁ h.andE₂)

theorem change_scale {A B C D : PTm n} {a b : ZT n}
    (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B C a)
    (eq : Γ ⊢[PRAAx] ZT.eq (a * ZT.ofNat D) (b * ZT.ofNat C)) :
    Γ ⊢[PRAAx] under A B D b := by
  have e := RationalFiniteSum.canonical_equal (normalize a C) (normalize b D) a b C D
    (normalize_well_formed _ _ hC) (normalize_well_formed _ _ hD)
    (normalize_preserves_value _ _ hC) (normalize_preserves_value _ _ hD) hC hD eq
  exact .andI h.andE₁ (transport _ _ _ _ _ _ _ _
    (cross_refl _ _ (GaussianPositiveRationalLogarithm.name_regular _ _ h.andE₁))
    (GaussianSignedNameExponentialOrder.constant_equal_cross _ _ (embed_congr e))
    h.andE₂)

theorem rational_under (q U V D : PTm n) (b : ZT n)
    (hq : Γ ⊢[PRAAx] nonzero q) (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D b) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D b := by
  have src : Γ ⊢[PRAAx] source (zabs (numeratorOf q)) (denominatorOf q) :=
    .andI hq (denominator_positive q)
  have e := RationalEmbeddedBound.cleared_bound q U V rate.andE₁.andE₂ cap
  have cmp := logarithm_order _ _ _ _ src rate.andE₁ (le_congr (mul_comm _ _) (mul_comm _ _) e)
  exact .andI src (order_trans _ _ _ _ _ _ cmp rate.andE₂)

/-! ## Section 2: General `under` Algebra and Finite-Product Logarithm Sums -/

theorem under_congr {A A' B B' D D' : PTm n} {a a' : ZT n}
    (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') (hDeq : Γ ⊢[PRAAx] D ≐ D')
    (ha : Γ ⊢[PRAAx] ZT.eq a a')
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] under A' B' D' a' := by
  have hD' : Γ ⊢[PRAAx] le one D' := le_congr (.eqRefl one) hDeq hD
  have hScaled : Γ ⊢[PRAAx] ZT.eq (a * ZT.ofNat D') (a' * ZT.ofNat D) := by
    have ea := ZT.toZ_eq ha
    have eD := natEq hDeq
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ea ⊢
    rw [ea, eD]
  have hChg := change_scale hD hD' h hScaled
  have hSrc' : Γ ⊢[PRAAx] source A' B' :=
    .andI (le_congr (.eqRefl one) hA hChg.andE₁.andE₁)
      (le_congr (.eqRefl one) hB hChg.andE₁.andE₂)
  exact .andI hSrc' (transport _ _ _ _ _ _ _ _
    (original_logarithm_proper A' B' A B hSrc' hChg.andE₁ ((congrMul hA.eqSymm hB).eqTrans (mul_comm A B')))
    (cross_refl _ _ (constant_regular _)) hChg.andE₂)

theorem under_one (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under one one D (ZT.ofNat zero) := by
  have hp := power zero hD (paid D (ZT.ofNat zero) hD)
  have hZero : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero * (ZT.ofNat zero + ZT.ofNat one)) (ZT.ofNat zero) := by
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat]
    ipra_simps
    ring
  exact under_congr hD (pw_zero _) (pw_zero _) (.eqRefl D) hZero hp

theorem under_mono {A B C E D : PTm n} {a : ZT n}
    (hAB : Γ ⊢[PRAAx] source A B) (hCE : Γ ⊢[PRAAx] under C E D a)
    (hle : Γ ⊢[PRAAx] le (A * E) (B * C)) :
    Γ ⊢[PRAAx] under A B D a :=
  .andI hAB (order_trans _ _ _ _ _ _ (logarithm_order A B C E hAB hCE.andE₁ hle) hCE.andE₂)

private theorem normalize_zero_eq_scalarZero (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat zero) D ≐ scalarZero := by
  apply RationalFiniteSum.canonical_equal _ _ (ZT.ofNat zero) (ZT.ofNat zero) D one
    (normalize_well_formed _ _ hD) (normalize_well_formed _ _ (le_refl one))
    (normalize_preserves_value _ _ hD) (normalize_preserves_value _ _ (le_refl one))
    hD (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem scale_four_succ_eq (k : PTm n) :
    Γ ⊢[PRAAx] two + (num 4 * k + two) ≐ num 4 * succ k := by
  apply deriveNat
  ipra_simps
  ring

private theorem prod_prefix_source (c g aPos aNeg : PTm 2) (m k y D : PTm n)
    (hkm : Γ ⊢[PRAAx] le k m)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      under (inst2 c (var 0) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)) (Syn.shift D)
        ⟨inst2 aPos (var 0) (Syn.shift y), inst2 aNeg (var 0) (Syn.shift y)⟩)) :
    Γ ⊢[PRAAx] source (ap2 (prodF c) k y) (ap2 (prodF g) k y) := by
  have hc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶ le one (inst2 c (var 0) (Syn.shift y))) := by
    refine .allI (.impI ?_)
    have hk : (lt (var 0) (Syn.shift k) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift m) :=
      lt_of_lt_of_le Prf.hyp0 (by simpa only [Fm.shift, Syn.shift, subst_le] using hkm.shift.wk)
    exact (hAll.allOpen.wk.impE hk).andE₁.andE₁
  have hg : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶ le one (inst2 g (var 0) (Syn.shift y))) := by
    refine .allI (.impI ?_)
    have hk : (lt (var 0) (Syn.shift k) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift m) :=
      lt_of_lt_of_le Prf.hyp0 (by simpa only [Fm.shift, Syn.shift, subst_le] using hkm.shift.wk)
    exact (hAll.allOpen.wk.impE hk).andE₁.andE₂
  exact .andI (prod_one_le_bounded c y k hc) (prod_one_le_bounded g y k hg)

local notation "hData" => GaussianHarmonicLogarithmName.data
local notation "hSample" => GaussianHarmonicLogarithmName.sample

/-- **Finite-product logarithm sum rule (`rh_global.tex` line 82)**:
from `D·log(c(i, y) / g(i, y)) ≤ a(i, y)` for every `i < m`, conclude
`D·log((∏_{i<m} c(i, y)) / (∏_{i<m} g(i, y))) ≤ ∑_{i<m} a(i, y)`. -/
theorem under_natProd (c g aPos aNeg : PTm 2) (m y D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      under (inst2 c (var 0) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)) (Syn.shift D)
        ⟨inst2 aPos (var 0) (Syn.shift y), inst2 aNeg (var 0) (Syn.shift y)⟩)) :
    Γ ⊢[PRAAx] under (ap2 (prodF c) m y) (ap2 (prodF g) m y) D
      ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ := by
  let H := GaussianHarmonicLogarithmName.nameF
  have hSrc : Γ ⊢[PRAAx] source (ap2 (prodF c) m y) (ap2 (prodF g) m y) :=
    prod_prefix_source c g aPos aNeg m m y D (le_refl m) hAll
  have hOrdH : Γ ⊢[PRAAx] realOrder H constantF
      (hData (ap2 (prodF c) m y) (ap2 (prodF g) m y))
      (embed (normalize ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ D)) := by
    refine order_from_envelope H constantF
      (hData (ap2 (prodF c) m y) (ap2 (prodF g) m y))
      (embed (normalize ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ D))
      (num 4 * m)
      (GaussianHarmonicLogarithmName.name_regular _ _ hSrc)
      (constant_regular _) (.allI ?_)
    let Δ₀ := Γ.map Fm.shift
    let p : PTm (n + 1) := var 0
    let m' := Syn.shift m
    let y' := Syn.shift y
    let D' := Syn.shift D
    have hD' : Δ₀ ⊢[PRAAx] le one D' := Order.shift_one_le hD
    have hAll' : Δ₀ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m') ⟶
        under (inst2 c (var 0) (Syn.shift y')) (inst2 g (var 0) (Syn.shift y')) (Syn.shift D')
          ⟨inst2 aPos (var 0) (Syn.shift y'), inst2 aNeg (var 0) (Syn.shift y')⟩) := by
      simpa only [Δ₀, m', y', D', Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        subst_under, subst_inst2, ZT.subst, Syn.subst_shift, Syn.up_zero, Syn.up_succ,
        Syn.shift, Syn.subst_subst, Syn.subst_var] using hAll.shift
    let P : Fm PTm (n + 2) :=
      le (var 0) (Syn.shift m') ⟶
        upper (fstT (hSample (Syn.shift p) (ap2 (prodF c) (var 0) (Syn.shift y')) (ap2 (prodF g) (var 0) (Syn.shift y'))))
          (normalize ⟨ap2 (sumF aPos) (var 0) (Syn.shift y'), ap2 (sumF aNeg) (var 0) (Syn.shift y')⟩ (Syn.shift D'))
          (num 4 * var 0) (unit (Syn.shift p))
    have atM : Δ₀ ⊢[PRAAx] P.subst (Syn.inst m') := by
      refine qfIndUpTo m' ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
      · simp only [P, Fm.subst_imp, subst_le, RationalValueBounds.subst_upper, subst_fstT,
          GaussianHarmonicLogarithmName.subst_sample, subst_ap2, subst_normalize, ZT.subst,
          PTm.subst_mul, PTm.subst_num, subst_unit, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
        refine .impI ?_
        have h0 : (le zero m' :: Δ₀) ⊢[PRAAx] _ :=
          order_at (Γ := le zero m' :: Δ₀) H constantF (hData one one) qzero p
            (GaussianHarmonicLogarithmName.below_one_samples (Γ := le zero m' :: Δ₀) one one
              (le_refl (Γ := le zero m' :: Δ₀) one))
        have hOrd0 : (le zero m' :: Δ₀) ⊢[PRAAx]
            upper (fstT (hSample p one one)) (normalize (ZT.ofNat zero) D') (num 4 * zero) (unit p) :=
          upper_congr (.eqRefl _)
            ((congrFst (constant_at p qzero)).eqTrans
              (RationalGaussianRealPart.real_zero.eqTrans (normalize_zero_eq_scalarZero D' hD'.wk).eqSymm))
            (.eqRefl _) (.eqRefl _) (upper_of_order _ _ (num 4 * zero) (unit p) h0)
        have eSample : (le zero m' :: Δ₀) ⊢[PRAAx]
            hSample p (ap2 (prodF c) zero y') (ap2 (prodF g) zero y') ≐ hSample p one one := by
          ipra_congr (GaussianHarmonicLogarithmName.sample (var 0) (var 1) (var 2) : PTm 3) with
            [.eqRefl p, prod_zero c y', prod_zero g y'] using [GaussianHarmonicLogarithmName.subst_sample]
        have eZ0 : (le zero m' :: Δ₀) ⊢[PRAAx]
            ZT.eq ⟨ap2 (sumF aPos) zero y', ap2 (sumF aNeg) zero y'⟩ (ZT.ofNat zero) := by
          have ea := natEq (sum_zero (Γ := le zero m' :: Δ₀) aPos y')
          have eb := natEq (sum_zero (Γ := le zero m' :: Δ₀) aNeg y')
          apply ZT.derive
          rw [ZT.toZ_ofNat]
          simp only [ZT.toZ]
          ipra_simps
          rw [ea, eb]
          ring
        have eNorm : (le zero m' :: Δ₀) ⊢[PRAAx]
            normalize ⟨ap2 (sumF aPos) zero y', ap2 (sumF aNeg) zero y'⟩ D' ≐ normalize (ZT.ofNat zero) D' := by
          refine RationalFiniteSum.canonical_equal _ _ _ _ D' D'
            (normalize_well_formed _ _ hD'.wk) (normalize_well_formed _ _ hD'.wk)
            (normalize_preserves_value _ _ hD'.wk) (normalize_preserves_value _ _ hD'.wk)
            hD'.wk hD'.wk ?_
          have ez := ZT.toZ_eq eZ0
          apply ZT.derive
          simp only [ZT.toZ_mul, ZT.toZ_ofNat] at ez ⊢
          rw [ez]
        exact upper_congr (congrFst eSample).eqSymm eNorm.eqSymm (.eqRefl _) (.eqRefl _) hOrd0
      · simp only [P, Fm.subst_imp, subst_le, RationalValueBounds.subst_upper, subst_fstT,
          GaussianHarmonicLogarithmName.subst_sample, subst_ap2, subst_normalize, ZT.subst,
          PTm.subst_mul, PTm.subst_num, PTm.subst_succ, subst_unit, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
        refine .impI ?_
        let k : PTm (n + 2) := var 0
        let p'' := Syn.shift p
        let m'' := Syn.shift m'
        let y'' := Syn.shift y'
        let D'' := Syn.shift D'
        let Δ := lt k m'' :: P :: Δ₀.map Fm.shift
        have hD'' : Δ ⊢[PRAAx] le one D'' := (Order.shift_one_le hD').wk.wk
        have hk_lt : Δ ⊢[PRAAx] lt k m'' := Prf.hyp0
        have hk_le : Δ ⊢[PRAAx] le k m'' := le_of_lt hk_lt
        have hIH : Δ ⊢[PRAAx]
            upper (fstT (hSample p'' (ap2 (prodF c) k y'') (ap2 (prodF g) k y'')))
              (normalize ⟨ap2 (sumF aPos) k y'', ap2 (sumF aNeg) k y''⟩ D'') (num 4 * k) (unit p'') :=
          Prf.hyp1.impE hk_le
        have hAll_s : Δ₀.map Fm.shift ⊢[PRAAx] .all (lt (var 0) (Syn.shift m'') ⟶
            under (inst2 c (var 0) (Syn.shift y'')) (inst2 g (var 0) (Syn.shift y'')) (Syn.shift D'')
              ⟨inst2 aPos (var 0) (Syn.shift y''), inst2 aNeg (var 0) (Syn.shift y'')⟩) := by
          simpa only [m'', y'', D'', Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
            subst_under, subst_inst2, ZT.subst, Syn.subst_shift, Syn.up_zero, Syn.up_succ,
            Syn.shift, Syn.subst_subst, Syn.subst_var] using hAll'.shift
        have hAll_Δ : Δ ⊢[PRAAx] _ := hAll_s.wk.wk
        have hSrc_k : Δ ⊢[PRAAx] source (ap2 (prodF c) k y'') (ap2 (prodF g) k y'') :=
          prod_prefix_source c g aPos aNeg m'' k y'' D'' hk_le hAll_Δ
        have hUnd_k : Δ ⊢[PRAAx]
            under (inst2 c k y'') (inst2 g k y'') D'' ⟨inst2 aPos k y'', inst2 aNeg k y''⟩ := by
          have inst_k := (hAll_Δ.allE k)
          simp only [Fm.subst_imp, subst_lt, subst_under, subst_inst2, ZT.subst,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at inst_k
          exact inst_k.impE hk_lt
        have hOrdH_k : Δ ⊢[PRAAx] realOrder H constantF
            (hData (inst2 c k y'') (inst2 g k y''))
            (embed (normalize ⟨inst2 aPos k y'', inst2 aNeg k y''⟩ D'')) :=
          transport _ _ _ _ _ _ _ _
            (cross_symm _ _ _ _ (GaussianHarmonicLogarithmName.cross_original _ _ hUnd_k.andE₁))
            (cross_refl _ _ (constant_regular _)) hUnd_k.andE₂
        have hpPos : Δ ⊢[PRAAx] le one (unit p'') := unit_positive p''
        have hStep_raw : Δ ⊢[PRAAx]
            upper (fstT (hSample p'' (inst2 c k y'') (inst2 g k y'')))
              (normalize ⟨inst2 aPos k y'', inst2 aNeg k y''⟩ D'') two (unit p'') :=
          upper_two_errors_same hpPos
            (upper_congr (.eqRefl _) (constant_scalar p'' D'' _ hD'') (.eqRefl _) (.eqRefl _)
              (real_order_at H constantF _ _ p'' p'' hOrdH_k))
        have hSum_upper : Δ ⊢[PRAAx]
            upper (fstT (qadd (hSample p'' (ap2 (prodF c) k y'') (ap2 (prodF g) k y''))
                (hSample p'' (inst2 c k y'') (inst2 g k y''))))
              (add (normalize ⟨ap2 (sumF aPos) k y'', ap2 (sumF aNeg) k y''⟩ D'')
                (normalize ⟨inst2 aPos k y'', inst2 aNeg k y''⟩ D''))
              (num 4 * k + two) (unit p'') :=
          upper_congr (RationalGaussianRealPart.real_add _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
            (RationalUpperAddition.add_upper_same hpPos hIH hStep_raw)
        have hFin : Δ ⊢[PRAAx] distanceBounded
            (hSample p'' (ap2 (prodF c) k y'' * inst2 c k y'') (ap2 (prodF g) k y'' * inst2 g k y''))
            (qadd (hSample p'' (ap2 (prodF c) k y'') (ap2 (prodF g) k y''))
              (hSample p'' (inst2 c k y'') (inst2 g k y''))) two (unit p'') :=
          GaussianHarmonicLogarithmProduct.finite_samples p''
            (ap2 (prodF c) k y'') (ap2 (prodF g) k y'') (inst2 c k y'') (inst2 g k y'')
            (.andI hSrc_k hUnd_k.andE₁)
        have hFinUp : Δ ⊢[PRAAx] upper
            (fstT (hSample p'' (ap2 (prodF c) k y'' * inst2 c k y'') (ap2 (prodF g) k y'' * inst2 g k y'')))
            (fstT (qadd (hSample p'' (ap2 (prodF c) k y'') (ap2 (prodF g) k y''))
              (hSample p'' (inst2 c k y'') (inst2 g k y'')))) two (unit p'') :=
          upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ two (unit p'') hpPos hFin)
        have hJoined := upper_triangle_same hpPos hFinUp hSum_upper
        have eProdSample : Δ ⊢[PRAAx]
            hSample p'' (ap2 (prodF c) (succ k) y'') (ap2 (prodF g) (succ k) y'') ≐
            hSample p'' (ap2 (prodF c) k y'' * inst2 c k y'') (ap2 (prodF g) k y'' * inst2 g k y'') := by
          ipra_congr (GaussianHarmonicLogarithmName.sample (var 0) (var 1) (var 2) : PTm 3) with
            [.eqRefl p'', prod_succ c k y'', prod_succ g k y'']
            using [GaussianHarmonicLogarithmName.subst_sample, inst2]
        have eSumSucc : Δ ⊢[PRAAx]
            add (normalize ⟨ap2 (sumF aPos) k y'', ap2 (sumF aNeg) k y''⟩ D'')
              (normalize ⟨inst2 aPos k y'', inst2 aNeg k y''⟩ D'') ≐
            normalize ⟨ap2 (sumF aPos) (succ k) y'', ap2 (sumF aNeg) (succ k) y''⟩ D'' := by
          refine (normalize_add D'' _ _ hD'').eqTrans ?_
          refine RationalFiniteSum.canonical_equal _ _ _ _ D'' D''
            (normalize_well_formed _ _ hD'') (normalize_well_formed _ _ hD'')
            (normalize_preserves_value _ _ hD'') (normalize_preserves_value _ _ hD'') hD'' hD'' ?_
          have ea := natEq (sum_succ (Γ := Δ) aPos k y'')
          have eb := natEq (sum_succ (Γ := Δ) aNeg k y'')
          apply ZT.derive
          simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat]
          simp only [ZT.toZ]
          ipra_simps
          dsimp only [inst2]
          rw [ea, eb]
          ring
        exact .impI (upper_congr (congrFst eProdSample).eqSymm eSumSucc (scale_four_succ_eq k) (.eqRefl _) hJoined).wk
    simp only [P, Fm.subst_imp, subst_le, RationalValueBounds.subst_upper, subst_fstT,
      GaussianHarmonicLogarithmName.subst_sample, subst_ap2, subst_normalize, ZT.subst,
      PTm.subst_mul, PTm.subst_num, subst_unit, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at atM
    have hRes := atM.impE (le_refl m')
    have hConst := upper_congr (.eqRefl _)
      (constant_scalar p D' ⟨ap2 (sumF aPos) m' y', ap2 (sumF aNeg) m' y'⟩ hD').eqSymm
      (.eqRefl _) (.eqRefl _) hRes
    simpa only [GaussianNamedRealOrderEnvelope.envelope, H, Δ₀, p, m', y', D', Syn.shift,
      RationalValueBounds.subst_upper, subst_fstT, subst_ap2, GaussianHarmonicLogarithmName.subst_data,
      GaussianHarmonicLogarithmName.sample, GaussianHarmonicLogarithmName.subst_sample,
      subst_embed, subst_normalize, ZT.subst, PTm.subst_mul, PTm.subst_num, subst_unit] using hConst
  exact .andI hSrc (transport _ _ _ _ _ _ _ _
    (GaussianHarmonicLogarithmName.cross_original _ _ hSrc)
    (cross_refl _ _ (constant_regular _)) hOrdH)

/-- **Weakened finite-product logarithm sum rule (`rh_global.tex` line 82)**:
combines `under_natProd` with a signed bound `∑_{i<m} a_i ≤ γ`. -/
theorem under_natProd_weaken (c g aPos aNeg : PTm 2) (m y D : PTm n) (γ : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hAll : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      under (inst2 c (var 0) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)) (Syn.shift D)
        ⟨inst2 aPos (var 0) (Syn.shift y), inst2 aNeg (var 0) (Syn.shift y)⟩))
    (hγ : Γ ⊢[PRAAx] zle ⟨ap2 (sumF aPos) m y, ap2 (sumF aNeg) m y⟩ γ) :
    Γ ⊢[PRAAx] under (ap2 (prodF c) m y) (ap2 (prodF g) m y) D γ :=
  under_weaken hD (under_natProd c g aPos aNeg m y D hD hAll) hγ

/-! ## Section 3: Explicit Binary-Range-Reduced Artanh Logarithm Enclosure -/

/-- Rescaled Robin odd-series name for the `log 2` component (`z = 1/3`). -/
def robinScaledF : PR 2 := GaussianNamedNaturalScale.nameF oddF

/-- Binary-range-reduced logarithm program `e·oddLog(1/3) + oddLog(d/s)`. -/
def robinSumF : PR 2 := addF robinScaledF oddF

/-- Packed data for `robinSumF` on positive rational `a/b ≥ 1`. -/
def robinSumData (a b : PTm n) : PTm n :=
  addData (GaussianRobinIntegerExponential.stageData (eb a b) (eb a b))
    (inputs (dt a b) (st a b))

@[simp] theorem subst_robinSumData {l : ℕ} (σ : Fin n → PTm l) (a b : PTm n) :
    Syn.subst σ (robinSumData a b) = robinSumData (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [robinSumData, GaussianNameArithmetic.subst_addData,
    GaussianRobinIntegerExponential.subst_stageData, subst_inputs, dt, st, Bt, eb,
    Search.mu, PTm.subst_monus, PTm.subst_add, PTm.subst_mul, PTm.subst_succ,
    PTm.subst_zero, subst_pairT, subst_ap2, pw, two, one]

private theorem naturalPoint_eq_embed (e : PTm n) :
    Γ ⊢[PRAAx] naturalPoint e ≐ embed (RationalCubeMidpoint.fraction e one) := by
  refine canonical_unique _ _ (ComplexLogarithmRemainder.scale e ComplexLogarithmRemainder.oneCode) one
    (ofGaussian_canonical _ _ (le_refl one)) (RationalGaussianEmbedding.embed_canonical _) (le_refl one)
    (natural_point_represents e) ?_
  have hrep := RationalGaussianEmbedding.embed_from_representation (Γ := Γ) (RationalCubeMidpoint.fraction e one)
    (ZT.ofNat e) one (RationalCubeMidpoint.fraction_represents e one (le_refl (Γ := Γ) one))
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) hrep
  apply equal_of_values <;>
    simp only [RationalGaussianEmbedding.native, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, re_scale, im_scale, re_one, im_one,
      ZT.toZ_ofNat] <;> (try ipra_simps) <;> ring

private theorem robinScaled_axis (e : PTm n) :
    Γ ⊢[PRAAx] axisSamples robinScaledF (GaussianRobinIntegerExponential.stageData e e) := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let e' := Syn.shift e
  let p : PTm (n + 1) := var 0
  let s := ap2 robinScaledF p (GaussianRobinIntegerExponential.stageData e' e')
  have hAt : Δ ⊢[PRAAx] s ≐
      qmul (embed (RationalCubeMidpoint.fraction e' one))
        (stored (GaussianRobinOddLogarithmName.cutoff (GaussianNamedNaturalScale.clock p e')) one c3) := by
    refine (GaussianNamedNaturalScale.sample_at oddF p e' e'
      GaussianRobinIntegerExponential.baseData).eqTrans ?_
    refine (natScale_as_product e' _).eqTrans ?_
    exact qmul_congr (naturalPoint_eq_embed e') (point_at _ one c3)
  have hAx : Δ ⊢[PRAAx] RationalGaussianEmbedding.axis
      (qmul (embed (RationalCubeMidpoint.fraction e' one))
        (stored (GaussianRobinOddLogarithmName.cutoff (GaussianNamedNaturalScale.clock p e')) one c3)) :=
    RationalGaussianEmbedding.axis_multiply _ _ (embed_axis _) (embed_axis _)
  simpa only [GaussianRealNameExponentialInjectivity.axisSamples, Δ, e', p, s,
    GaussianRobinIntegerExponential.subst_stageData, Syn.shift] using
    RationalGaussianEmbedding.axis_congr hAt.eqSymm hAx

private theorem odd_axis (a b : PTm n) :
    Γ ⊢[PRAAx] axisSamples oddF (inputs a b) := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let a' := Syn.shift a
  let b' := Syn.shift b
  let p : PTm (n + 1) := var 0
  have hAt : Δ ⊢[PRAAx] ap2 oddF p (inputs a' b') ≐
      stored (GaussianRobinOddLogarithmName.cutoff p) a' b' :=
    point_at p a' b'
  simpa only [GaussianRealNameExponentialInjectivity.axisSamples, Δ, a', b', p,
    subst_inputs, Syn.shift] using RationalGaussianEmbedding.axis_congr hAt.eqSymm (embed_axis _)

private theorem robin_product_eq_fraction (a b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (_ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] qmul (naturalPoint (pw two (eb a b))) (quotient a (Bt a b)) ≐
      GaussianPositiveRationalLogarithm.fraction a b := by
  let e := eb a b
  let p2 := pw two e
  let dBt := Bt a b
  have hdBt : Γ ⊢[PRAAx] le one dBt := one_le_Bt hb
  have hMul := qmul_represents (naturalPoint p2) (quotient a dBt)
    (ComplexLogarithmRemainder.scale p2 ComplexLogarithmRemainder.oneCode)
    (GaussianRobinLogarithmParity.native a) one dBt (le_refl one) hdBt
    (natural_point_represents p2) (ofGaussian_represents _ _ hdBt)
  have hEqScale : Γ ⊢[PRAAx] b * p2 ≐ dBt := .eqRefl _
  have hRes := rescale_to (GaussianPositiveRationalLogarithm.fraction a b)
    (ComplexLogarithmRemainder.scale a ComplexLogarithmRemainder.oneCode) b p2 dBt
    (ofGaussian_represents _ _ hb) hEqScale
  refine canonical_unique _ _
    (ComplexLogarithmRemainder.scale p2 (ComplexLogarithmRemainder.scale a ComplexLogarithmRemainder.oneCode))
    dBt (qmul_canonical _ _) (ofGaussian_canonical _ _ hb) hdBt
    (represents_congr (.eqRefl _) ?_ (one_mul dBt) hMul) hRes
  apply equal_of_values <;>
    simp only [GaussianRobinLogarithmParity.native, re_mul, im_mul, re_scale, im_scale,
      re_one, im_one] <;> ring

/-- Equivalence between `logF` and `robinSumF` (binary range reduction + odd artanh series). -/
theorem robin_log_cross (a b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] crossEquivalent logF robinSumF (logData a b) (robinSumData a b) := by
  let e := eb a b
  let R₁ := GaussianRobinIntegerExponential.radius e
  let R := R₁ + num 3
  let X₁ := GaussianRobinIntegerExponential.stageData e e
  let X₂ := inputs (dt a b) (st a b)
  have hSrc : Γ ⊢[PRAAx] source a b := .andI (le_trans hb ha) hb
  have hIn1 := GaussianExponentialRadiusIndependence.input_widen robinScaledF R₁ R X₁
    (GaussianRobinIntegerExponential.stage_input (Γ := Γ) e e (le_refl (Γ := Γ) e))
    (le_add_right R₁ (num 3))
  have hIn2 := GaussianExponentialRadiusIndependence.input_widen oddF (num 3) R X₂
    (odd_input (dt a b) (st a b) (GaussianRobinLogRangeReduction.reduced_source a b hb ha))
    (le_add_left (num 3) R₁)
  have hInLog := exponential_input a b hSrc
  have hInSum := GaussianExponentialReference.add_input robinScaledF oddF R X₁ X₂ hIn1 hIn2
  have hExp1 := cross_trans _ _ _ _ _ _
    (GaussianExponentialRadiusIndependence.same_input_cross robinScaledF R R₁ X₁ hIn1
      (GaussianRobinIntegerExponential.stage_input (Γ := Γ) e e (le_refl (Γ := Γ) e)))
    (GaussianRobinIntegerExponential.original_Robin_integer_scaled_exponential e)
  have hExp2 := cross_trans _ _ _ _ _ _
    (GaussianExponentialRadiusIndependence.same_input_cross oddF R (num 3) X₂ hIn2
      (odd_input (dt a b) (st a b) (GaussianRobinLogRangeReduction.reduced_source a b hb ha)))
    (original_binary_component a b hb ha)
  have hMult := GaussianGammaAdjacentCutoff.multiply_cross
    (GaussianRadiusExponentialName.nameF robinScaledF) constantF
    (GaussianRadiusExponentialName.nameF oddF) constantF
    (GaussianRadiusExponentialName.data R X₁) (naturalPoint (pw two e))
    (GaussianRadiusExponentialName.data R X₂) (quotient a (Bt a b))
    (GaussianRadiusExponentialName.name_regular _ _ _ hIn1) (constant_regular _)
    (GaussianRadiusExponentialName.name_regular _ _ _ hIn2) (constant_regular _)
    hExp1 hExp2
  have hConst := cross_trans _ _ _ _ _ _
    (GaussianGammaWeierstrassApproximant.constant_product_cross (Γ := Γ)
      (naturalPoint (pw two e)) (quotient a (Bt a b)))
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (robin_product_eq_fraction a b hb ha))
  have hAddExp := GaussianExponentialAddition.exponential_add_cross robinScaledF oddF R X₁ X₂
    (le_of_eq_add (d := R₁ + two) (by dsimp only [R]; ipra_ring)) hIn1 hIn2
  have hExpMatch := cross_trans _ _ _ _ _ _ (exponential_fraction a b hSrc)
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (cross_trans _ _ _ _ _ _ hMult hConst)) hAddExp)
  exact independent_radii_injective logF robinSumF (radius a b) (R + R)
    (logData a b) (robinSumData a b) hInLog hInSum (exact_rational_axis a b)
    (sum_axis robinScaledF oddF X₁ X₂ (robinScaled_axis e) (odd_axis (dt a b) (st a b)))
    hExpMatch

private theorem robin_term_le_upper {p s W : PTm n}
    (hs : Γ ⊢[PRAAx] s ≐ succ (pred s)) (hWp : Γ ⊢[PRAAx] W ≐ succ (pred W))
    (hW : Γ ⊢[PRAAx] s * s ≐ W + p * p) (L K : PTm n) :
    Γ ⊢[PRAAx] le (Nz L p s * Ud K p s W) (Un K p s W * Dz L p s) := by
  have h1 := (log_name hs hWp hW L K).andE₁.andE₁
  have h2 := (log_name hs hWp hW K L).andE₂
  have h3 := (log_name hs hWp hW K L).andE₁.andE₂
  have h1' : Γ ⊢[PRAAx] le (Nz L p s * Dz (K + L) p s) (Nz (K + L) p s * Dz L p s) :=
    le_congr (congrMul (.eqRefl _) (Dz_congr p s (add_comm L K)))
      (congrMul (Nz_congr p s (add_comm L K)) (.eqRefl _)) h1
  exact frac_trans (Ud_pos hs hWp (K + L) p) (frac_trans (Dz_pos hs (K + L) p) h1' h2) h3

private theorem robin_pair_eq_fraction (e n1 d1 n2 d2 : PTm n)
    (hd1 : Γ ⊢[PRAAx] le one d1) (hd2 : Γ ⊢[PRAAx] le one d2) :
    Γ ⊢[PRAAx]
      qadd (qmul (naturalPoint e) (GaussianRobinLowerDecomposition.fraction n1 d1))
        (GaussianRobinLowerDecomposition.fraction n2 d2) ≐
      GaussianRobinLowerDecomposition.fraction (e * n1 * d2 + n2 * d1) (d1 * d2) := by
  let E := d1 * d2
  let f := qmul (naturalPoint e) (ofGaussian (GaussianRobinLogarithmParity.native n1) d1)
  let g := ofGaussian (GaussianRobinLogarithmParity.native n2) d2
  have hE := positive_product _ _ hd1 hd2
  have raw := qmul_represents (naturalPoint e) (ofGaussian (GaussianRobinLogarithmParity.native n1) d1)
    _ _ one d1 (le_refl one) hd1 (natural_point_represents e) (ofGaussian_represents _ _ hd1)
  have inner : Γ ⊢[PRAAx] GaussianRationalHorner.represents f
      (GaussianRobinLogarithmParity.native (e * n1)) d1 := by
    refine represents_congr (.eqRefl _) ?_ (one_mul _) raw
    apply equal_of_values <;>
      simp only [GaussianRobinLogarithmParity.native, re_scale, im_scale, re_one, im_one,
        re_mul, im_mul] <;> ipra_simps <;> ring
  have first := rescale_to f _ d1 d2 E inner (.eqRefl _)
  have second := rescale_to g _ d2 d1 E (ofGaussian_represents _ _ hd2) (mul_comm _ _)
  have outer := qadd_represents f g _ _ E hE first second
  have nativeSum : Γ ⊢[PRAAx] equal
      (ComplexLogarithmRemainder.add
        (ComplexLogarithmRemainder.scale d2 (GaussianRobinLogarithmParity.native (e * n1)))
        (ComplexLogarithmRemainder.scale d1 (GaussianRobinLogarithmParity.native n2)))
      (GaussianRobinLogarithmParity.native (e * n1 * d2 + n2 * d1)) := by
    apply equal_of_values <;>
      simp only [GaussianRobinLogarithmParity.native, re_scale, im_scale, re_one, im_one,
        re_add, im_add] <;> ipra_simps <;> ring
  have r := GaussianRationalHorner.cleared_input_exact (qadd f g) _ E (qadd_canonical _ _) hE
    (represents_congr (.eqRefl _) nativeSum (.eqRefl _) outer)
  exact (qadd_congr
    (qmul_congr (.eqRefl _) (GaussianRobinLowerDecomposition.fraction_native n1 d1 hd1))
    (GaussianRobinLowerDecomposition.fraction_native n2 d2 hd2)).eqTrans
    (r.eqTrans (GaussianRobinLowerDecomposition.fraction_native (e * n1 * d2 + n2 * d1) E hE).eqSymm)

private theorem robin_fraction_le {A B C E : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] le (A * E) (C * B)) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (GaussianRobinLowerDecomposition.fraction A B))
      (fstT (GaussianRobinLowerDecomposition.fraction C E)) := by
  have hrL := RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat A) B hB
  have hrR := RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat C) E hE
  have eL' : Γ ⊢[PRAAx] fstT (GaussianRobinLowerDecomposition.fraction A B) ≐
      RationalCubeMidpoint.fraction A B :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hB))
  have eR' : Γ ⊢[PRAAx] fstT (GaussianRobinLowerDecomposition.fraction C E) ≐
      RationalCubeMidpoint.fraction C E :=
    (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hE))
  refine rationalLE_congr eL'.eqSymm eR'.eqSymm ?_
  apply RationalArithmetic.order_of_representations _ _ (ZT.ofNat A) (ZT.ofNat C) B E hrL hrR hB hE
  ipra_zle sl h

private theorem subst_hi_embed {l : ℕ} (σ : Fin n → PTm l) (a b K : PTm n) :
    Syn.subst σ (embed (RationalCubeMidpoint.fraction (hiN a b K) (hiD a b K))) =
      GaussianRobinLowerDecomposition.fraction (hiN (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K))
        (hiD (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K)) := by
  rw [subst_embed, RationalCubeMidpoint.subst_fraction]
  have eN : Syn.subst σ (hiN a b K) = hiN (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K) := by
    simp only [hiN, dt, st, Bt, Wt, eb, c3, c8, Search.mu, pw, two, one,
      PTm.subst_monus, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
      subst_pairT, subst_ap2]
  have eD : Syn.subst σ (hiD a b K) = hiD (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K) := by
    simp only [hiD, dt, st, Bt, Wt, eb, c3, c8, Search.mu, pw, two, one,
      PTm.subst_monus, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
      subst_pairT, subst_ap2]
  rw [eN, eD]
  rfl

private theorem subst_lo_embed {l : ℕ} (σ : Fin n → PTm l) (a b K : PTm n) :
    Syn.subst σ (embed (RationalCubeMidpoint.fraction (loN a b K) (loD a b K))) =
      GaussianRobinLowerDecomposition.fraction (loN (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K))
        (loD (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K)) := by
  rw [subst_embed, RationalCubeMidpoint.subst_fraction]
  have eN : Syn.subst σ (loN a b K) = loN (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K) := by
    simp only [loN, dt, st, Bt, eb, c3, Search.mu, pw, two, one,
      PTm.subst_monus, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
      subst_pairT, subst_ap2]
  have eD : Syn.subst σ (loD a b K) = loD (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ K) := by
    simp only [loD, dt, st, Bt, eb, c3, Search.mu, pw, two, one,
      PTm.subst_monus, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
      subst_pairT, subst_ap2]
  rw [eN, eD]
  rfl

/-- **Explicit artanh upper enclosure (`rh_global.tex` lines 84–89)**:
`log(a/b) ≤ hi(a/b, K)` for `1 ≤ b ≤ a` and arbitrary cutoff `K`. -/
theorem robin_log_upper (a b K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData a b)
      (embed (RationalCubeMidpoint.fraction (hiN a b K) (hiD a b K))) := by
  let e := eb a b
  let R₁ := GaussianRobinIntegerExponential.radius e
  let X₁ := GaussianRobinIntegerExponential.stageData e e
  let X₂ := inputs (dt a b) (st a b)
  have reg1 := GaussianRobinIntegerExponential.stage_input (Γ := Γ) e e (le_refl (Γ := Γ) e)
  have reg2 := odd_input (dt a b) (st a b) (GaussianRobinLogRangeReduction.reduced_source a b hb ha)
  have hOrd : Γ ⊢[PRAAx] realOrder robinSumF constantF (robinSumData a b)
      (embed (RationalCubeMidpoint.fraction (hiN a b K) (hiD a b K))) := by
    refine order_from_envelope robinSumF constantF (robinSumData a b)
      (embed (RationalCubeMidpoint.fraction (hiN a b K) (hiD a b K))) (num 3)
      (add_fast robinScaledF oddF X₁ X₂ reg1.andE₁ reg2.andE₁) (constant_regular _) (.allI ?_)
    let Δ := Γ.map Fm.shift
    let p : PTm (n + 1) := var 0
    let a' := Syn.shift a; let b' := Syn.shift b; let K' := Syn.shift K
    have hb' : Δ ⊢[PRAAx] le one b' := Order.shift_one_le hb
    have ha' : Δ ⊢[PRAAx] le b' a' := by simpa [Δ, a', b', Fm.shift, Syn.shift] using ha.shift
    let e' := eb a' b'
    let X₁' := GaussianRobinIntegerExponential.stageData e' e'
    let X₂' := inputs (dt a' b') (st a' b')
    have r1' := (GaussianRobinIntegerExponential.stage_input (Γ := Δ) e' e' (le_refl (Γ := Δ) e')).andE₁
    have r2' := (odd_input (dt a' b') (st a' b')
      (GaussianRobinLogRangeReduction.reduced_source a' b' hb' ha')).andE₁
    have hAdd := add_sample_error robinScaledF oddF X₁' X₂' p r1' r2'
    let L₁ := GaussianRobinOddLogarithmName.cutoff (GaussianNamedNaturalScale.clock p e')
    let L₂ := GaussianRobinOddLogarithmName.cutoff p
    have hAt1 : Δ ⊢[PRAAx] ap2 robinScaledF p X₁' ≐
        qmul (naturalPoint e') (stored L₁ one c3) :=
      (GaussianNamedNaturalScale.sample_at oddF p e' e'
        GaussianRobinIntegerExponential.baseData).eqTrans
        ((natScale_as_product e' _).eqTrans (qmul_congr (.eqRefl _) (point_at _ one c3)))
    have hAt2 : Δ ⊢[PRAAx] ap2 oddF p X₂' ≐ stored L₂ (dt a' b') (st a' b') :=
      point_at p (dt a' b') (st a' b')
    have hd1 : Δ ⊢[PRAAx] le one (Dz L₁ one c3) :=
      Common.one_le_of_pos (Dz_pos c3_pos L₁ one)
    have hd2 : Δ ⊢[PRAAx] le one (Dz L₂ (dt a' b') (st a' b')) :=
      Common.one_le_of_pos (Dz_pos (st_pos hb' ha') L₂ _)
    have hSumEq : Δ ⊢[PRAAx] qadd (ap2 robinScaledF p X₁') (ap2 oddF p X₂') ≐
        GaussianRobinLowerDecomposition.fraction
          (e' * Nz L₁ one c3 * Dz L₂ (dt a' b') (st a' b') +
            Nz L₂ (dt a' b') (st a' b') * Dz L₁ one c3)
          (Dz L₁ one c3 * Dz L₂ (dt a' b') (st a' b')) :=
      (qadd_congr hAt1 hAt2).eqTrans (robin_pair_eq_fraction e' _ _ _ _ hd1 hd2)
    have hNear : Δ ⊢[PRAAx] distanceBounded (ap2 robinSumF p (addData X₁' X₂')) _ (num 3) (unit p) :=
      distance_congr (.eqRefl _) hSumEq (by unfold GaussianNameRingLaws.three; ipra_ring) (.eqRefl _) hAdd
    have hUp1 := robin_term_le_upper (Γ := Δ) c3_pos c8_pos c3_sq L₁ K'
    have hUp2 := robin_term_le_upper (st_pos hb' ha') (Wt_pos hb' ha') (st_sq hb' ha') L₂ K'
    have hProdLe := frac_sum e' hUp1 hUp2
    have hD_pos : Δ ⊢[PRAAx] le one (hiD a' b' K') := Common.one_le_of_pos (hiD_pos hb' ha' K')
    have hOrdFrac := robin_fraction_le (positive_product _ _ hd1 hd2) hD_pos hProdLe
    have hLeftUp := upper_of_radius _ _ _ _
      (scalar_coordinate_distance _ _ (num 3) (unit p) (unit_positive p) hNear)
    have hBound := upper_order_right _ _ _ (num 3) (unit p) hLeftUp hOrdFrac
    have hConst : Δ ⊢[PRAAx] _ := congrFst (constant_at (Γ := Δ) p (GaussianRobinLowerDecomposition.fraction (hiN a' b' K') (hiD a' b' K')))
    have hRes : Δ ⊢[PRAAx]
        upper (fstT (ap2 robinSumF p (robinSumData a' b')))
          (fstT (ap2 constantF p (GaussianRobinLowerDecomposition.fraction (hiN a' b' K') (hiD a' b' K'))))
          (num 3) (unit p) :=
      upper_congr (.eqRefl _) hConst.eqSymm (.eqRefl _) (.eqRefl _) hBound
    simpa only [Δ, p, a', b', K', Syn.shift, subst_robinSumData, subst_hi_embed,
      PTm.subst_num, subst_unit] using hRes
  exact transport _ _ _ _ _ _ _ _ (robin_log_cross a b hb ha)
    (cross_refl _ _ (constant_regular _)) hOrd

/-- **Explicit artanh lower enclosure (`rh_global.tex` lines 84–89)**:
`lo(a/b, K) ≤ log(a/b)` for `1 ≤ b ≤ a` and arbitrary cutoff `K`. -/
theorem robin_log_lower (a b K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] realOrder constantF logF
      (embed (RationalCubeMidpoint.fraction (loN a b K) (loD a b K))) (logData a b) := by
  let e := eb a b
  let X₁ := GaussianRobinIntegerExponential.stageData e e
  let X₂ := inputs (dt a b) (st a b)
  have reg1 := GaussianRobinIntegerExponential.stage_input (Γ := Γ) e e (le_refl (Γ := Γ) e)
  have reg2 := odd_input (dt a b) (st a b) (GaussianRobinLogRangeReduction.reduced_source a b hb ha)
  have hReg := add_fast robinScaledF oddF X₁ X₂ reg1.andE₁ reg2.andE₁
  have hOrd : Γ ⊢[PRAAx] realOrder constantF robinSumF
      (embed (RationalCubeMidpoint.fraction (loN a b K) (loD a b K))) (robinSumData a b) := by
    refine order_from_envelope constantF robinSumF
      (embed (RationalCubeMidpoint.fraction (loN a b K) (loD a b K))) (robinSumData a b) (num 5)
      (constant_regular _) hReg (.allI ?_)
    let Δ := Γ.map Fm.shift
    let p : PTm (n + 1) := var 0
    let a' := Syn.shift a; let b' := Syn.shift b; let K' := Syn.shift K
    let q := p + K'
    have hb' : Δ ⊢[PRAAx] le one b' := Order.shift_one_le hb
    have ha' : Δ ⊢[PRAAx] le b' a' := by simpa [Δ, a', b', Fm.shift, Syn.shift] using ha.shift
    let e' := eb a' b'
    let X₁' := GaussianRobinIntegerExponential.stageData e' e'
    let X₂' := inputs (dt a' b') (st a' b')
    have reg' := add_fast robinScaledF oddF X₁' X₂'
      (GaussianRobinIntegerExponential.stage_input (Γ := Δ) e' e' (le_refl (Γ := Δ) e')).andE₁
      (odd_input (dt a' b') (st a' b') (GaussianRobinLogRangeReduction.reduced_source a' b' hb' ha')).andE₁
    have hShiftErr := GaussianNamedBoundedProductObservation.later_sample_error
      robinSumF p q (addData X₁' X₂') reg' (le_add_right p K')
    have hAddErr := distance_symmetric _ _ _ _ (unit_positive q)
      (add_sample_error robinScaledF oddF X₁' X₂' q
        (GaussianRobinIntegerExponential.stage_input (Γ := Δ) e' e' (le_refl (Γ := Δ) e')).andE₁
        (odd_input (dt a' b') (st a' b') (GaussianRobinLogRangeReduction.reduced_source a' b' hb' ha')).andE₁)
    have hAddErrP : Δ ⊢[PRAAx] distanceBounded
        (qadd (ap2 robinScaledF q X₁') (ap2 oddF q X₂'))
        (ap2 robinSumF q (addData X₁' X₂')) (num 3) (unit p) :=
      distance_radius_mono _ _ _ _ (num 3) (unit p) (unit_positive q) (unit_positive p)
        (le_congr (by unfold GaussianNameRingLaws.three; ipra_ring) (mul_comm _ _)
          (mul_le_mul_right (num 3) (GaussianExponentialReference.unit_monotone (Γ := Δ) (le_add_right p K'))))
        hAddErr
    let L₁ := GaussianRobinOddLogarithmName.cutoff (GaussianNamedNaturalScale.clock q e')
    let L₂ := GaussianRobinOddLogarithmName.cutoff q
    have hAt1 : Δ ⊢[PRAAx] ap2 robinScaledF q X₁' ≐ qmul (naturalPoint e') (stored L₁ one c3) :=
      (GaussianNamedNaturalScale.sample_at oddF q e' e'
        GaussianRobinIntegerExponential.baseData).eqTrans
        ((natScale_as_product e' _).eqTrans (qmul_congr (.eqRefl _) (point_at _ one c3)))
    have hAt2 : Δ ⊢[PRAAx] ap2 oddF q X₂' ≐ stored L₂ (dt a' b') (st a' b') :=
      point_at q (dt a' b') (st a' b')
    have hd1 : Δ ⊢[PRAAx] le one (Dz L₁ one c3) :=
      Common.one_le_of_pos (Dz_pos c3_pos L₁ one)
    have hd2 : Δ ⊢[PRAAx] le one (Dz L₂ (dt a' b') (st a' b')) :=
      Common.one_le_of_pos (Dz_pos (st_pos hb' ha') L₂ _)
    let Fq := GaussianRobinLowerDecomposition.fraction
      (e' * Nz L₁ one c3 * Dz L₂ (dt a' b') (st a' b') +
        Nz L₂ (dt a' b') (st a' b') * Dz L₁ one c3)
      (Dz L₁ one c3 * Dz L₂ (dt a' b') (st a' b'))
    have hSumEq : Δ ⊢[PRAAx] qadd (ap2 robinScaledF q X₁') (ap2 oddF q X₂') ≐ Fq :=
      (qadd_congr hAt1 hAt2).eqTrans (robin_pair_eq_fraction e' _ _ _ _ hd1 hd2)
    have hLo1 : Δ ⊢[PRAAx] le (Nz K' one c3 * Dz L₁ one c3) (Nz L₁ one c3 * Dz K' one c3) := by
      have hKL1 : Δ ⊢[PRAAx] le K' L₁ := le_of_eq_add (d := p + e' + num 7)
        (by dsimp only [L₁, q]; unfold GaussianRobinOddLogarithmName.cutoff GaussianNamedNaturalScale.clock; ipra_ring)
      have raw1 := (log_name (Γ := Δ) c3_pos c8_pos c3_sq K' (monus L₁ K')).andE₁.andE₁
      exact le_congr (congrMul (.eqRefl _) (Dz_congr one c3 (eq_add_of_le hKL1).eqSymm))
        (congrMul (Nz_congr one c3 (eq_add_of_le hKL1).eqSymm) (.eqRefl _)) raw1
    have hLo2 : Δ ⊢[PRAAx]
        le (Nz K' (dt a' b') (st a' b') * Dz L₂ (dt a' b') (st a' b'))
          (Nz L₂ (dt a' b') (st a' b') * Dz K' (dt a' b') (st a' b')) := by
      have hKL2 : Δ ⊢[PRAAx] le K' L₂ := le_of_eq_add (d := p + num 5)
        (by dsimp only [L₂, q]; unfold GaussianRobinOddLogarithmName.cutoff; ipra_ring)
      have raw2 := (log_name (st_pos hb' ha') (Wt_pos hb' ha') (st_sq hb' ha')
        K' (monus L₂ K')).andE₁.andE₁
      exact le_congr (congrMul (.eqRefl _) (Dz_congr _ _ (eq_add_of_le hKL2).eqSymm))
        (congrMul (Nz_congr _ _ (eq_add_of_le hKL2).eqSymm) (.eqRefl _)) raw2
    have hLoFrac := robin_fraction_le (Common.one_le_of_pos (loD_pos hb' ha' K'))
      (positive_product _ _ hd1 hd2) (frac_sum e' hLo1 hLo2)
    have hTotErr : Δ ⊢[PRAAx] distanceBounded Fq (ap2 robinSumF p (addData X₁' X₂')) (num 5) (unit p) :=
      distance_congr hSumEq (.eqRefl _) (by ipra_ring) (.eqRefl _)
        (distance_triangle_same _ _ _ _ _ _ (unit_positive p) hAddErrP hShiftErr)
    have hRightUp := upper_of_radius _ _ _ _
      (scalar_coordinate_distance _ _ (num 5) (unit p) (unit_positive p) hTotErr)
    have hBound := upper_order_left _ _ _ (num 5) (unit p) hLoFrac hRightUp
    have hConst : Δ ⊢[PRAAx] _ := congrFst (constant_at (Γ := Δ) p (GaussianRobinLowerDecomposition.fraction (loN a' b' K') (loD a' b' K')))
    have hRes : Δ ⊢[PRAAx]
        upper (fstT (ap2 constantF p (GaussianRobinLowerDecomposition.fraction (loN a' b' K') (loD a' b' K'))))
          (fstT (ap2 robinSumF p (robinSumData a' b')))
          (num 5) (unit p) :=
      upper_congr hConst.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) hBound
    simpa only [Δ, p, a', b', K', Syn.shift, subst_robinSumData, subst_lo_embed,
      PTm.subst_num, subst_unit] using hRes
  exact transport _ _ _ _ _ _ _ _ (cross_refl _ _ (constant_regular _))
    (cross_symm _ _ _ _ (robin_log_cross a b hb ha)) hOrd

/-- `under a b D α` from the binary-range-reduced upper bound `hi(a/b, K) ≤ α/D` when `1 ≤ b ≤ a`. -/
theorem under_of_robin_ge_one (a b K D : PTm n) (α : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) (hD : Γ ⊢[PRAAx] le one D)
    (hle : Γ ⊢[PRAAx] zle (ZT.ofNat (hiN a b K * D)) (α * ZT.ofNat (hiD a b K))) :
    Γ ⊢[PRAAx] under a b D α := by
  have hSrc : Γ ⊢[PRAAx] source a b := .andI (le_trans hb ha) hb
  have hDhi : Γ ⊢[PRAAx] le one (hiD a b K) := Common.one_le_of_pos (hiD_pos hb ha K)
  have hCmp : Γ ⊢[PRAAx] rationalLE
      (fstT (embed (RationalCubeMidpoint.fraction (hiN a b K) (hiD a b K))))
      (fstT (embed (normalize α D))) := by
    have eL : Γ ⊢[PRAAx] fstT (embed (RationalCubeMidpoint.fraction (hiN a b K) (hiD a b K))) ≐
        RationalCubeMidpoint.fraction (hiN a b K) (hiD a b K) :=
      (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hDhi))
    have eR : Γ ⊢[PRAAx] fstT (embed (normalize α D)) ≐ normalize α D :=
      (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ hD))
    refine rationalLE_congr eL.eqSymm eR.eqSymm ?_
    exact RationalArithmetic.order_of_representations _ _ (ZT.ofNat (hiN a b K)) α
      (hiD a b K) D (RationalCubeMidpoint.fraction_represents _ _ hDhi)
      (normalize_preserves_value α D hD) hDhi hD (by ipra_zle zsl hle)
  exact .andI hSrc (order_trans _ _ _ _ _ _ (robin_log_upper a b K hb ha) (constant_order _ _ hCmp))

private theorem constant_add_embed (x y : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (addF constantF constantF) constantF
      (addData (embed x) (embed y)) (embed (add x y)) := by
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (add_fast _ _ _ _ (constant_regular _) (constant_regular _)) (constant_regular _)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let x' := Syn.shift x; let y' := Syn.shift y; let p : PTm (n + 1) := var 0
  have read : Δ ⊢[PRAAx] ap2 (addF constantF constantF) p (addData (embed x') (embed y')) ≐
      ap2 constantF p (embed (add x' y')) :=
    (GaussianExponentialReference.add_sample constantF constantF (embed x') (embed y') p).eqTrans
      ((qadd_congr (constant_at _ _) (constant_at _ _)).eqTrans
        ((embed_add x' y').eqSymm.eqTrans (constant_at p (embed (add x' y'))).eqSymm))
  simpa only [GaussianNameConjugation.pointwiseEqual, Δ, x', y', p, Syn.shift,
    GaussianNameArithmetic.subst_addData, subst_embed, RationalArithmetic.subst_add] using read

/-- `under a b D α` from the binary-range-reduced lower bound `-lo(b/a, K) ≤ α/D` when `1 ≤ a ≤ b`. -/
theorem under_of_robin_le_one (a b K D : PTm n) (α : ZT n)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) (hD : Γ ⊢[PRAAx] le one D)
    (hle : Γ ⊢[PRAAx] zle (-(ZT.ofNat (loN b a K * D))) (α * ZT.ofNat (loD b a K))) :
    Γ ⊢[PRAAx] under a b D α := by
  have hb : Γ ⊢[PRAAx] le one b := le_trans ha hab
  have hSrcAB : Γ ⊢[PRAAx] source a b := .andI ha hb
  have hSrcBA : Γ ⊢[PRAAx] source b a := .andI hb ha
  have hDlo : Γ ⊢[PRAAx] le one (loD b a K) := Common.one_le_of_pos (loD_pos ha hab K)
  let P := embed (RationalCubeMidpoint.fraction (loN b a K) (loD b a K))
  let Q := embed (normalize α D)
  have hOne : Γ ⊢[PRAAx] under one one one (ZT.ofNat zero) := under_one one (le_refl one)
  have hZeroLog : Γ ⊢[PRAAx] realOrder (addF logF logF) constantF
      (addData (logData a b) (logData b a)) (embed scalarZero) := by
    have hProd : Γ ⊢[PRAAx] crossEquivalent (addF logF logF) logF
        (addData (logData a b) (logData b a)) (logData one one) :=
      cross_trans _ _ _ _ _ _
        (cross_symm _ _ _ _ (rational_logarithm_product a b b a hSrcAB hSrcBA))
        (original_logarithm_proper (a * b) (b * a) one one
          (.andI (positive_product _ _ ha hb) (positive_product _ _ hb ha))
          (.andI (le_refl one) (le_refl one)) (by ipra_ring))
    exact transport _ _ _ _ _ _ _ _ hProd
      (GaussianSignedNameExponentialOrder.constant_equal_cross _ _
        (embed_congr (normalize_zero_eq_scalarZero one (le_refl one))))
      hOne.andE₂
  have hAddLower : Γ ⊢[PRAAx] realOrder (addF logF constantF) (addF logF logF)
      (addData (logData a b) P) (addData (logData a b) (logData b a)) :=
    GaussianGammaEulerRationalLogOrder.add_order _ _ _ _ _ _ _ _
      (GaussianGammaEulerRationalLogOrder.order_refl logF (logData a b)
        (GaussianPositiveRationalLogarithm.name_regular a b hSrcAB))
      (robin_log_lower b a K ha hab)
  have hSumLeZero : Γ ⊢[PRAAx] realOrder (addF logF constantF) constantF
      (addData (logData a b) P) (embed scalarZero) :=
    order_trans _ _ _ _ _ _ hAddLower hZeroLog
  have hSumZeroOrd : Γ ⊢[PRAAx] realOrder (addF (addF logF constantF) constantF) (addF constantF constantF)
      (addData (addData (logData a b) P) Q) (addData (embed scalarZero) Q) :=
    GaussianGammaEulerRationalLogOrder.add_order _ _ _ _ _ _ _ _ hSumLeZero
      (GaussianGammaEulerRationalLogOrder.order_refl constantF Q (constant_regular Q))
  have hRhsEq : Γ ⊢[PRAAx] add (scalarZero : PTm n) (normalize α D) ≐ normalize α D := by
    apply RationalFiniteSum.canonical_equal _ _ (ZT.ofNat zero * ZT.ofNat D + α * ZT.ofNat one) α
      (one * D) D (add_guard _ _) (normalize_well_formed _ _ hD)
      (represents_add _ _ _ _ _ _ (normalize_preserves_value (ZT.ofNat zero) one (le_refl one))
        (normalize_preserves_value α D hD))
      (normalize_preserves_value α D hD) (positive_product _ _ (le_refl one) hD) hD
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring
  have hSumZeroQ : Γ ⊢[PRAAx] realOrder (addF (addF logF constantF) constantF) constantF
      (addData (addData (logData a b) P) Q) Q :=
    transport _ _ _ _ _ _ _ _
      (cross_refl _ _ (add_fast _ _ _ _
        (add_fast _ _ _ _ (GaussianPositiveRationalLogarithm.name_regular a b hSrcAB) (constant_regular P))
        (constant_regular Q)))
      (cross_trans _ _ _ _ _ _ (constant_add_embed scalarZero (normalize α D))
        (GaussianSignedNameExponentialOrder.constant_equal_cross _ _ (embed_congr hRhsEq)))
      hSumZeroOrd
  have hNonneg : Γ ⊢[PRAAx] rationalLE
      (fstT (embed (scalarZero : PTm n)))
      (fstT (embed (add (RationalCubeMidpoint.fraction (loN b a K) (loD b a K)) (normalize α D)))) := by
    have eL : Γ ⊢[PRAAx] fstT (embed (scalarZero : PTm n)) ≐ scalarZero :=
      (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ (le_refl one)))
    have hAddPos := positive_product (Γ := Γ) (loD b a K) D hDlo hD
    have eR : Γ ⊢[PRAAx]
        fstT (embed (add (RationalCubeMidpoint.fraction (loN b a K) (loD b a K)) (normalize α D))) ≐
        add (RationalCubeMidpoint.fraction (loN b a K) (loD b a K)) (normalize α D) :=
      (fst_pair _ _).eqTrans (normalize_fixed_point _ (add_guard _ _))
    refine rationalLE_congr eL.eqSymm eR.eqSymm ?_
    have hrSum := represents_add _ _ _ _ _ _
      (RationalCubeMidpoint.fraction_represents (loN b a K) (loD b a K) hDlo)
      (normalize_preserves_value α D hD)
    apply RationalArithmetic.order_of_representations _ _ (ZT.ofNat zero) _ one (loD b a K * D)
      (normalize_preserves_value (ZT.ofNat zero) one (le_refl one)) hrSum (le_refl one) hAddPos
    ipra_zle 0 + zsl hle
  have hZeroLePQ : Γ ⊢[PRAAx] realOrder constantF (addF constantF constantF)
      (embed scalarZero) (addData P Q) :=
    transport _ _ _ _ _ _ _ _
      (cross_refl _ _ (constant_regular _))
      (cross_symm _ _ _ _ (constant_add_embed (RationalCubeMidpoint.fraction (loN b a K) (loD b a K)) (normalize α D)))
      (constant_order _ _ hNonneg)
  have hLogLeSum : Γ ⊢[PRAAx] realOrder (addF logF constantF) (addF logF (addF constantF constantF))
      (addData (logData a b) (embed scalarZero)) (addData (logData a b) (addData P Q)) :=
    GaussianGammaEulerRationalLogOrder.add_order _ _ _ _ _ _ _ _
      (GaussianGammaEulerRationalLogOrder.order_refl logF (logData a b)
        (GaussianPositiveRationalLogarithm.name_regular a b hSrcAB))
      hZeroLePQ
  have hConstZero : Γ ⊢[PRAAx] crossEquivalent constantF GaussianNameRingLaws.zeroF
      (embed scalarZero) (logData a b) := by
    apply GaussianNameConjugation.equal_samples_cross _ _ _ _ (constant_regular _) (zero_fast _)
    refine .allI ?_
    have hShiftZero : (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift (embed (scalarZero : PTm n)) ≐ qzero := by
      simpa only [Fm.shift, Fm.subst_eq, Syn.shift, GaussianRationalHorner.subst_qzero] using
        (embed_zero (Γ := Γ)).shift
    exact (constant_at (var 0) (Syn.shift (embed (scalarZero : PTm n)))).eqTrans
      (hShiftZero.eqTrans (zero_at (var 0) (Syn.shift (logData a b))).eqSymm)
  have hAddZero : Γ ⊢[PRAAx] crossEquivalent (addF logF GaussianNameRingLaws.zeroF)
      (addF logF constantF) (addData (logData a b) (logData a b))
      (addData (logData a b) (embed scalarZero)) :=
    add_equivalent logF logF GaussianNameRingLaws.zeroF constantF
      (logData a b) (logData a b) (logData a b) (embed scalarZero)
      (GaussianPositiveRationalLogarithm.name_regular a b hSrcAB)
      (GaussianPositiveRationalLogarithm.name_regular a b hSrcAB)
      (zero_fast _) (constant_regular _)
      (GaussianNameEquivalence.diagonal_refl _ _)
      (cross_to_diagonal _ _ _ _ (cross_symm _ _ _ _ hConstZero))
  have hLeft : Γ ⊢[PRAAx] crossEquivalent logF (addF logF constantF)
      (logData a b) (addData (logData a b) (embed scalarZero)) :=
    cross_trans _ _ _ _ _ _
      (cross_symm _ _ _ _ (GaussianNameRingLaws.add_zero logF (logData a b)
        (GaussianPositiveRationalLogarithm.name_regular a b hSrcAB)))
      hAddZero
  have hAssoc : Γ ⊢[PRAAx] crossEquivalent (addF logF (addF constantF constantF))
      (addF (addF logF constantF) constantF)
      (addData (logData a b) (addData P Q)) (addData (addData (logData a b) P) Q) :=
    cross_symm _ _ _ _ (add_associative logF constantF constantF (logData a b) P Q
      (GaussianPositiveRationalLogarithm.name_regular a b hSrcAB) (constant_regular P) (constant_regular Q))
  have hLogLeSumQ : Γ ⊢[PRAAx] realOrder logF (addF (addF logF constantF) constantF)
      (logData a b) (addData (addData (logData a b) P) Q) :=
    transport _ _ _ _ _ _ _ _ hLeft hAssoc hLogLeSum
  exact .andI hSrcAB (order_trans _ _ _ _ _ _ hLogLeSumQ hSumZeroQ)

/-- `under a b D α` from a symmetric pair of binary-range-reduced enclosures:
- for `b ≤ a`: `hi(a/b, K) ≤ α/D`
- for `a ≤ b`: `-lo(b/a, K) ≤ α/D` -/
theorem under_of_robin_enclosure (a b K D : PTm n) (α : ZT n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hGe : Γ ⊢[PRAAx] le b a ⟶ zle (ZT.ofNat (hiN a b K * D)) (α * ZT.ofNat (hiD a b K)))
    (hLe : Γ ⊢[PRAAx] le a b ⟶ zle (-(ZT.ofNat (loN b a K * D))) (α * ZT.ofNat (loD b a K))) :
    Γ ⊢[PRAAx] under a b D α := by
  refine .orE (le_total b a) ?_ ?_
  · exact under_of_robin_ge_one a b K D α hb.wk Prf.hyp0 hD.wk (hGe.wk.impE Prf.hyp0)
  · exact under_of_robin_le_one a b K D α ha.wk Prf.hyp0 hD.wk (hLe.wk.impE Prf.hyp0)

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
