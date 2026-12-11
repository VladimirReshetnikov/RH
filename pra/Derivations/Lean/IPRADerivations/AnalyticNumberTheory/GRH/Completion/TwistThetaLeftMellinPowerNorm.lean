import IPRADerivations.Analysis.Euler.Integration.GaussianEulerIntegrandName
import IPRADerivations.Analysis.Euler.PositiveAxis.UnitTime.Logarithms.GaussianEulerUnitLogarithmicTime
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Core.BinderTactics

/-!
# The actual critical-line Mellin power has reciprocal-time squared norm

The original positive-time power has argument `(s-1) log u`. At
`Re(s)=1/2`, doubling its real argument yields `log(1/u)`. The
identity concerns the original named power and its independent
primitive-recursive observations.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPowerNorm

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re add mul scale oneCode eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianEulerIntegrandName (powerExponentF powerExponentData powerRadius powerClock power_exponent_at coefficient)
open GaussianExponentialRealPart (squareF squareData squarePrecision doubleRealF doubleRealData double_real_regular
  double_real_input double_real_sample conjugate_sum)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_to_diagonal point_at)
open GaussianNameRingLaws (negativeF negativeData negative_fast negative_at)
open GaussianPositiveRationalLogarithm (logF sample sample_axis sample_canonical name_regular fraction)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors distance_two_errors_same)
open GaussianRationalHorner (qadd qmul qzero canonical represents_congr canonical_unique positive_product)
open GaussianRationalMetric (qnegative qnormSq distanceBounded)
open GaussianRationalReciprocal (conjugate re_conjugate im_conjugate)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add rescale_to)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_add im_add re_mul im_mul re_scale im_scale
  re_sub im_sub re_neg im_neg re_one im_one)
open RationalGaussianEmbedding (embed native embed_represents canonical_axis_roundtrip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfReal (z B : PTm n) : Fm PTm n := ZT.eq (ZT.ofNat two*re z) (ZT.ofNat B)
ipra_subst halfReal

private theorem twice_real_product (z B a b p : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal z B) :
    let x := qmul (coefficient z B) (sample p a b)
    Γ ⊢[PRAAx] qadd x (point x) ≐ qnegative (sample p a b) := by
  intro x
  let u := GaussianRootAlgebra.sub z (scale B oneCode)
  let l := sample p a b
  let m := native (RationalSupMetric.numeratorOf (fstT l))
  let L := RationalSupMetric.denominatorOf (fstT l)
  let v := mul u m
  let E := B*L
  have hL : Γ ⊢[PRAAx] le one L := RationalArgmin.denominator_positive _
  have hE : Γ ⊢[PRAAx] le one E := positive_product B L hB hL
  have ell := canonical_axis_roundtrip l (sample_canonical (Γ := Γ) p a b) (sample_axis p a b)
  have lr := represents_congr ell (equal_refl _) (.eqRefl _) (embed_represents (fstT l))
  have prod := GaussianRationalHorner.qmul_represents _ _ _ _ _ _ hB hL (GaussianEulerIntegrandName.coefficient_represents z B hB) lr
  have left := GaussianRationalHorner.qadd_represents x (point x) v (conjugate v) E hE prod
    (point_represents x v E hE prod)
  have right := rescale_to (qnegative l) (ComplexLogarithmRemainder.neg m) L B E
    (GaussianRationalMetric.qnegative_represents l m L lr) (mul_comm L B)
  have hReal : ZT.toZ Γ (ZT.ofNat two*re z) = ZT.toZ Γ (ZT.ofNat B) := ZT.toZ_eq half
  have nativeEq : Γ ⊢[PRAAx] equal (add v (conjugate v)) (scale B (ComplexLogarithmRemainder.neg m)) := by
    apply equal_of_values
    · simp only [v,u,m,re_add,re_conjugate,re_mul,re_sub,im_sub,re_scale,im_scale,
        re_neg,re_one,im_one,native,eval_re_code,eval_im_code,ZT.toZ_mul,ZT.toZ_ofNat] at hReal ⊢
      ipra_simps
      linear_combination ZT.toZ Γ (RationalSupMetric.numeratorOf (fstT l))*hReal
    · simp only [v,u,m,im_add,im_conjugate,im_mul,im_scale,im_neg,native,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _ (GaussianRationalHorner.qadd_canonical _ _) (GaussianRationalMetric.qnegative_canonical _)
    hE (represents_congr (.eqRefl _) nativeEq (.eqRefl _) left) right

private def exponentClock (p z B a b : PTm n) : PTm n :=
  powerClock (exponent two p) z B a b
ipra_subst exponentClock

private theorem double_exponent_at (p z B a b : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (half : Γ ⊢[PRAAx] halfReal z B) :
    Γ ⊢[PRAAx] ap2 (doubleRealF powerExponentF) p (doubleRealData (powerExponentData z B a b)) ≐
      qnegative (sample (exponentClock p z B a b) a b) := by
  let x := powerExponentData z B a b
  let v := ap2 powerExponentF (exponent two p) x
  have e : Γ ⊢[PRAAx] v ≐ qmul (coefficient z B) (sample (exponentClock p z B a b) a b) :=
    power_exponent_at (Γ := Γ) (exponent two p) z B a b
  have c : Γ ⊢[PRAAx] point v ≐ point (qmul (coefficient z B) (sample (exponentClock p z B a b) a b)) := by
    ipra_congr (point (var 0) : PTm 1) with [e]
  exact (double_real_sample powerExponentF p x).eqTrans ((conjugate_sum v).eqSymm.eqTrans
    ((qadd_congr e c).eqTrans (twice_real_product z B a b (exponentClock p z B a b) hB half)))

private theorem reciprocal_log (a b : PTm n) (h : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b) :
    Γ ⊢[PRAAx] crossEquivalent (negativeF logF) logF
      (negativeData (GaussianPositiveRationalLogarithm.data a b)) (GaussianPositiveRationalLogarithm.data b a) := by
  let H := GaussianHarmonicLogarithmName.nameF
  let x := GaussianHarmonicLogarithmName.data a b
  let y := GaussianPositiveRationalLogarithm.data a b
  have ordinary : Γ ⊢[PRAAx] crossEquivalent logF H y x :=
    GaussianHarmonicLogarithmName.cross_original a b h
  have first : Γ ⊢[PRAAx] crossEquivalent (negativeF logF) (negativeF H) (negativeData y) (negativeData x) :=
    GaussianNameRingLaws.negative_equivalent logF H y x
      (name_regular a b h) (GaussianHarmonicLogarithmName.name_regular a b h)
      (cross_to_diagonal logF H y x ordinary)
  have neg := GaussianEulerUnitLogarithmicTime.harmonic_negative_cross a b h
  have next := cross_symm logF H (GaussianPositiveRationalLogarithm.data b a) (GaussianHarmonicLogarithmName.data b a)
    (GaussianHarmonicLogarithmName.cross_original b a (.andI h.andE₂ h.andE₁))
  exact cross_trans (negativeF logF) (negativeF H) logF (negativeData y) (negativeData x)
    (GaussianPositiveRationalLogarithm.data b a) first
    (cross_trans (negativeF H) H logF (negativeData x) (GaussianHarmonicLogarithmName.data b a)
      (GaussianPositiveRationalLogarithm.data b a) neg next)

private theorem negative_log_at (p a b : PTm n) : Γ ⊢[PRAAx]
    ap2 (negativeF logF) p (negativeData (GaussianPositiveRationalLogarithm.data a b)) ≐
      qnegative (sample (exponent (one+one) p) a b) := by
  let l := sample (exponent (one+one) p) a b
  have same : Γ ⊢[PRAAx] GaussianRationalMetric.qsub qzero l ≐ qnegative l :=
    qzero_add _ (GaussianRationalMetric.qnegative_canonical l)
  exact (negative_at logF (GaussianPositiveRationalLogarithm.data a b) p).eqTrans
    ((GaussianNameArithmetic.recode_congr same).eqTrans
      (GaussianExponentialReference.recode_fixed _ (GaussianRationalMetric.qnegative_canonical l)))

private theorem original_exponent_comparison (p z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b) (half : Γ ⊢[PRAAx] halfReal z B) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (doubleRealF powerExponentF) p (doubleRealData (powerExponentData z B a b)))
      (ap2 (negativeF logF) p (negativeData (GaussianPositiveRationalLogarithm.data a b))) two (unit p) := by
  let r := exponentClock p z B a b
  let t := exponent (one+one) p
  let y := GaussianPositiveRationalLogarithm.data a b
  have hr : Γ ⊢[PRAAx] le p r := le_trans (le_add_right _ _) (le_add_right _ _)
  have ht : Γ ⊢[PRAAx] le p t := le_add_right _ _
  have near := distance_two_errors _ _ _ _ _ (unit_positive r) (unit_positive t) (unit_positive p)
    (GaussianExponentialReference.unit_monotone hr) (GaussianExponentialReference.unit_monotone ht)
    (point_at logF y r t (name_regular a b hs.andE₂))
  exact distance_congr (double_exponent_at p z B a b hs.andE₁ half).eqSymm (negative_log_at p a b).eqSymm
    (.eqRefl _) (.eqRefl _) (GaussianNamedDifference.negative_distance _ _ _ _ (unit_positive p) near)

private theorem original_exponent_cross (z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b) (half : Γ ⊢[PRAAx] halfReal z B) :
    Γ ⊢[PRAAx] crossEquivalent (doubleRealF powerExponentF) (negativeF logF)
      (doubleRealData (powerExponentData z B a b)) (negativeData (GaussianPositiveRationalLogarithm.data a b)) := by
  have regular := GaussianEulerIntegrandName.power_exponent_regular z B a b hs
  apply GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ two
    (double_real_regular powerExponentF _ regular) (negative_fast _ _ (name_regular a b hs.andE₂))
  ipra_enter with [hs, half] using [GaussianEulerIntegrandName.subst_source, subst_halfReal]
  let sh (a : PTm n) := Syn.shift a
  simpa only [GaussianValueNormalizerExtensionality.rawDiagonal,GaussianExponentialRealPart.subst_doubleRealData,
    GaussianEulerIntegrandName.subst_powerExponentData, GaussianPositiveRationalLogarithm.subst_data,
    GaussianNameRingLaws.subst_negativeData, Syn.shift, sh, one, two, PTm.subst_succ, PTm.subst_zero] using
    original_exponent_comparison (var 0) (sh z) (sh B) (sh a) (sh b) hs half

/-- The actual squared-modulus name of the original left-edge power is
the constant reciprocal time, including both independent observations. -/
theorem original_square_cross (z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b) (half : Γ ⊢[PRAAx] halfReal z B) :
    Γ ⊢[PRAAx] crossEquivalent (squareF powerF) constantF (squareData powerF (powerData z B a b)) (fraction b a) := by
  let x := powerExponentData z B a b
  let R := powerRadius z B a b
  let y := GaussianPositiveRationalLogarithm.data b a
  let H := doubleRealF powerExponentF
  have original := GaussianEulerIntegrandName.power_input z B a b hs
  have logSource : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source b a := .andI hs.andE₂.andE₂ hs.andE₂.andE₁
  have exponent := cross_trans _ _ _ _ _ _ (original_exponent_cross z B a b hs half)
    (reciprocal_log a b hs.andE₂)
  have exp := GaussianExponentialRadiusIndependence.independent_radii_proper H logF (R+R)
    (GaussianPositiveRationalLogarithm.radius b a) (doubleRealData x) y
    (double_real_input powerExponentF R x original) (GaussianPositiveRationalLogarithm.exponential_input b a logSource) exponent
  exact cross_trans _ _ _ _ _ _ (GaussianExponentialRealPart.exponential_norm_square powerExponentF R x original)
    (cross_trans _ _ _ _ _ _ exp (GaussianPositiveRationalLogarithm.exponential_fraction b a logSource))

theorem original_square_sample (p z B a b : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B a b) (half : Γ ⊢[PRAAx] halfReal z B) :
    let x := powerData z B a b
    let t := squarePrecision powerF p x
    Γ ⊢[PRAAx] distanceBounded (embed (qnormSq (ap2 powerF t x))) (fraction b a) two (unit p) := by
  intro x t
  have observed := GaussianNameEquivalence.cross_at (squareF powerF) constantF (squareData powerF x)
    (fraction b a) p p (original_square_cross z B a b hs half)
  exact distance_two_errors_same (unit_positive p)
    (distance_congr (GaussianExponentialRealPart.square_sample powerF p x) (constant_at p (fraction b a))
      (.eqRefl _) (.eqRefl _) observed)

#print axioms original_square_cross
#print axioms original_square_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPowerNorm
