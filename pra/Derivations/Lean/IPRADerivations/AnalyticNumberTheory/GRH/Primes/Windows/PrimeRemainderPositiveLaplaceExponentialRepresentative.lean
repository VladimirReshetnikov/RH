import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceRationalExponential
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound

/-! A squared exponential of the half exponent gives certified
nonnegative observations for the same original rational power name. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceExponentialRepresentative

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianExponentialRealPart (squareF squareData doubleRealF doubleRealData)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameArithmetic (addF addData multiplyF multiplyData add_fast multiply_fast)
open GaussianNameConjugation (equal_samples_cross pointwiseEqual)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_to_diagonal)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRationalLogarithm (logF)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (qadd canonical canonical_unique ofGaussian_canonical represents_congr positive_product)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open PrimeRemainderPositiveLaplaceRationalExponential (exponentF exponentData exponent_regular radius)
open RationalGaussianEmbedding (axis axis_congr axis_multiply canonical_axis_roundtrip)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exponent_real_at (a b j w p : PTm n) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] canonical (ap2 exponentF p (exponentData a b j w)) ⋏
      axis (ap2 exponentF p (exponentData a b j w)) := by
  let c := radiusPoint j w
  let l := GaussianPositiveRationalLogarithm.data b a
  let t := GaussianFastValueCut.exponent (GaussianNameArithmetic.multiplyModulus constantF logF c l) p
  let y := GaussianRationalHorner.qmul c (ap2 logF t l)
  have r : Γ ⊢[PRAAx] ap2 exponentF p (exponentData a b j w) ≐ y :=
    (GaussianNameArithmetic.multiply_at (Γ := Γ) constantF logF c l p).eqTrans
      ((GaussianNameArithmetic.recode_congr
        (GaussianRationalSyntheticDivision.qmul_congr (constant_at t c) (.eqRefl _))).eqTrans
        (GaussianExponentialReference.recode_fixed _ (GaussianRationalHorner.qmul_canonical _ _)))
  exact .andI (GaussianRationalHorner.canonical_congr r (GaussianRationalHorner.qmul_canonical _ _))
    (axis_congr r.eqSymm (axis_multiply _ _ (actual_positive_fraction j w hw).andE₁
      (GaussianPositiveRationalLogarithm.sample_axis t b a)))

private theorem exponent_fixed_at (a b j w p : PTm n) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] ap2 (GaussianNameConjugation.nameF exponentF) p (exponentData a b j w) ≐
      ap2 exponentF p (exponentData a b j w) := by
  let c := ap2 exponentF p (exponentData a b j w)
  have r := exponent_real_at a b j w p hw
  have e := canonical_axis_roundtrip c r.andE₁ r.andE₂
  exact (GaussianNameConjugation.sample_at exponentF p (exponentData a b j w)).eqTrans
    ((GaussianRationalConjugation.point_congr e.eqSymm).eqTrans
      ((GaussianRationalConjugation.point_embed (fstT c)).eqTrans e))

private theorem exponent_fixed (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNameConjugation.nameF exponentF) exponentF
      (exponentData a b j w) (exponentData a b j w) := by
  have h := exponent_regular a b j w ha hb
  apply equal_samples_cross _ _ _ _ (GaussianNameConjugation.regular _ _ h) h
  refine .allI ?_
  have s : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift w) := by simpa [Fm.shift,Syn.shift] using hw.shift
  simpa only [pointwiseEqual,Syn.shift,PrimeRemainderPositiveLaplaceRationalExponential.subst_exponentData] using
    exponent_fixed_at (Syn.shift a) (Syn.shift b) (Syn.shift j) (Syn.shift w) (var 0) s

private theorem add_halves (j w : PTm n) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] qadd (radiusPoint j (two*w)) (radiusPoint j (two*w)) ≐ radiusPoint j w := by
  let D := two*w
  let c := radiusPoint j D
  let g := radiusNumerator j
  have hD := positive_product (Γ := Γ) _ _ Common.one_le_two hw
  have u := GaussianRationalHorner.qadd_represents _ _ g g D hD (radius_represents j D hD) (radius_represents j D hD)
  have read : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add g g) (radiusNumerator (j*two)) := by
    apply equal_of_values <;>
      simp only [g,re_add,im_add,radiusNumerator,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  have eq := canonical_unique _ _ _ D (GaussianRationalHorner.qadd_canonical c c) (ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) read (.eqRefl _) u) (radius_represents (j*two) D hD)
  exact eq.eqTrans ((radius_congr (.eqRefl _) (mul_comm two w)).eqTrans (radius_rescale j w two hw Common.one_le_two))

private theorem constant_halves (j w : PTm n) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] crossEquivalent (addF constantF constantF) constantF
      (addData (radiusPoint j (two*w)) (radiusPoint j (two*w))) (radiusPoint j w) := by
  let c := radiusPoint j (two*w)
  let z := radiusPoint j w
  apply equal_samples_cross _ _ _ _ (add_fast _ _ c c (constant_regular c) (constant_regular c)) (constant_regular z)
  refine .allI ?_
  let q : PTm (n+1) := var 0
  let C := Syn.shift c
  let Z := Syn.shift z
  have e : Γ.map Fm.shift ⊢[PRAAx] qadd C C ≐ Z := by
    simpa [Fm.shift,C,Z,c,z,Syn.shift,two,one] using (add_halves j w hw).shift
  let t := GaussianFastValueCut.exponent two q
  have read := (GaussianExponentialReference.add_sample (Γ := Γ.map Fm.shift) constantF constantF C C q).eqTrans
    ((GaussianRationalSyntheticDivision.qadd_congr (constant_at t C) (constant_at t C)).eqTrans e)
  simpa only [pointwiseEqual,Syn.shift,q,C,Z,GaussianNameArithmetic.subst_addData] using read.eqTrans (constant_at q Z).eqSymm

/-- The actual log exponent has zero imaginary part, so adding its
half to the conjugate of its half recovers the original real exponent. -/
theorem doubled_half_exponent (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] crossEquivalent (doubleRealF exponentF) exponentF
      (doubleRealData (exponentData a b j (two*w))) (exponentData a b j w) := by
  let x := exponentData a b j (two*w)
  let l := GaussianPositiveRationalLogarithm.data b a
  let c := radiusPoint j (two*w)
  let z := radiusPoint j w
  let f := exponentF
  let g := GaussianNameConjugation.nameF f
  have hx := exponent_regular a b j (two*w) ha hb
  have hc := constant_regular (Γ := Γ) c
  have hz := constant_regular (Γ := Γ) z
  have hl := GaussianPositiveRationalLogarithm.name_regular b a (.andI hb ha)
  have fix := exponent_fixed a b j (two*w) ha hb (positive_product _ _ Common.one_le_two hw)
  have change := GaussianNameArithmetic.add_equivalent f f g f x x x x hx hx (GaussianNameConjugation.regular f x hx) hx
    (GaussianNameEquivalence.diagonal_refl f x) (cross_to_diagonal _ _ _ _ fix)
  have distribute := GaussianNameRingLaws.right_distributive constantF constantF logF c c l hc hc hl
  have named := GaussianGammaAdjacentCutoff.multiply_cross (addF constantF constantF) constantF logF logF
    (addData c c) z l l (add_fast _ _ _ _ hc hc) hz hl hl (constant_halves j w hw) (cross_refl _ _ hl)
  exact cross_trans _ _ _ _ _ _ change (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distribute) named)

def nameF : PR 2 := squareF PrimeRemainderPositiveLaplaceRationalExponential.nameF
def data (a b j w : PTm n) : PTm n := squareData PrimeRemainderPositiveLaplaceRationalExponential.nameF
  (PrimeRemainderPositiveLaplaceRationalExponential.data a b j (two*w))
def sample (p a b j w : PTm n) : PTm n := ap2 nameF p (data a b j w)

theorem sample_positive (p a b j w : PTm n) : Γ ⊢[PRAAx] positive (sample p a b j w) :=
  GaussianExponentialRealPart.square_sample_positive _ _ _

theorem sample_canonical (p a b j w : PTm n) : Γ ⊢[PRAAx] canonical (sample p a b j w) :=
  GaussianNameArithmetic.multiply_canonical _ _ _ _ _

theorem name_regular (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pointCN nameF (data a b j w) :=
  GaussianExponentialRealPart.square_regular _ _
    (PrimeRemainderPositiveLaplaceRationalExponential.name_regular a b j (two*w) ha hb)

/-- The positive observations name the same original exponential
of the rational multiple of the rational logarithm. -/
theorem original_exponential (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] crossEquivalent nameF PrimeRemainderPositiveLaplaceRationalExponential.nameF
      (data a b j w) (PrimeRemainderPositiveLaplaceRationalExponential.data a b j w) := by
  let x := exponentData a b j (two*w)
  let y := exponentData a b j w
  let R := radius a b j (two*w)
  have hx := exponential_input exponentF x (exponent_regular a b j (two*w) ha hb)
  have hy := exponential_input exponentF y (exponent_regular a b j w ha hb)
  have square := GaussianExponentialRealPart.exponential_norm_square exponentF R x hx
  have hd := GaussianExponentialRealPart.double_real_input exponentF R x hx
  have exactMeasure := GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    hd hy (doubled_half_exponent a b j w ha hb hw)
  exact cross_trans _ _ _ _ _ _ square exactMeasure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceExponentialRepresentative
