import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedRationalPower
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart

/-!
# A nonnegative representative for the rational harmonic exponential

The squared norm of the literal half-coordinate exponential gives
nonnegative rational observations. The conjugation and addition laws
identify this name with the original harmonic exponential name.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterPositiveExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusNumerator radius_represents)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialRealPart (squareF squareData square_regular square_sample_positive)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerShift (negativeLogData)
open GaussianGammaFiniteApproximantName (logF logExponentF log_sample_at exponential_input)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalHorner (qmul qadd canonical_unique represents_congr positive_product)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalSyntheticDivision (qmul_congr)
open RawCharacterNamedAnchorExponential (exponentF exponentData exponent_regular nameF data name_regular exponential_add)
open RawCharacterNamedRationalPower (weightCoordinate weightData exponentRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def positiveF : PR 2 := squareF nameF
def positiveData (N a b : PTm n) : PTm n := squareData nameF (weightData N a (b*two))
def positiveSample (p N a b : PTm n) : PTm n := ap2 positiveF p (positiveData N a b)

theorem sample_positive (p N a b : PTm n) : Γ ⊢[PRAAx]
    GaussianPositiveRealArithmetic.positive (positiveSample p N a b) :=
  square_sample_positive nameF p (weightData N a (b*two))

private def productClock (f g : PR 2) (p x y : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus f g x y) p

private theorem product_sample (f g : PR 2) (p x y : PTm n) : Γ ⊢[PRAAx]
    ap2 (multiplyF f g) p (multiplyData f g x y) ≐
      qmul (ap2 f (productClock f g p x y) x) (ap2 g (productClock f g p x y) y) :=
  (GaussianNameArithmetic.multiply_at f g x y p).eqTrans
    (GaussianExponentialReference.recode_fixed _ (GaussianRationalHorner.qmul_canonical _ _))

private theorem product_fixed (f g : PR 2) (p x y : PTm n)
    (hf : Γ ⊢[PRAAx] point (ap2 f (productClock f g p x y) x) ≐ ap2 f (productClock f g p x y) x)
    (hg : Γ ⊢[PRAAx] point (ap2 g (productClock f g p x y) y) ≐ ap2 g (productClock f g p x y) y) :
    Γ ⊢[PRAAx] point (ap2 (multiplyF f g) p (multiplyData f g x y)) ≐ ap2 (multiplyF f g) p (multiplyData f g x y) :=
  let read := product_sample (Γ := Γ) f g p x y
  (point_congr read).eqTrans ((point_mul _ _).eqTrans ((qmul_congr hf hg).eqTrans read.eqSymm))

private theorem log_fixed (p N : PTm n) : Γ ⊢[PRAAx] point (ap2 logF p N) ≐ ap2 logF p N :=
  let read := log_sample_at (Γ := Γ) p N
  (point_congr read).eqTrans ((GaussianRationalConjugation.point_embed _).eqTrans read.eqSymm)

private theorem minus_one_fixed : Γ ⊢[PRAAx] point (minusOne : PTm n) ≐ minusOne :=
  (GaussianRationalConjugation.point_negative _).eqTrans
    (GaussianInverseBinomialRows.negative_congr GaussianRationalConjugation.point_one)

private theorem constant_fixed (p z : PTm n) (hz : Γ ⊢[PRAAx] point z ≐ z) :
    Γ ⊢[PRAAx] point (ap2 constantF p z) ≐ ap2 constantF p z :=
  (point_congr (constant_at p z)).eqTrans (hz.eqTrans (constant_at p z).eqSymm)

private theorem negative_log_fixed (p N : PTm n) :
    Γ ⊢[PRAAx] point (ap2 logExponentF p (negativeLogData N)) ≐ ap2 logExponentF p (negativeLogData N) :=
  product_fixed logF constantF p N minusOne (log_fixed _ _) (constant_fixed _ _ minus_one_fixed)

private theorem coordinate_fixed (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] point (weightCoordinate a b) ≐ weightCoordinate a b :=
  let representation := radius_represents a b hb
  canonical_unique _ _ _ _ (GaussianRationalConjugation.point_canonical (weightCoordinate a b))
    (GaussianRationalHorner.ofGaussian_canonical _ _ hb) hb
    (represents_congr (.eqRefl _) (GaussianRationalConjugation.native_real (ZT.ofNat a)) (.eqRefl _)
      (GaussianRationalConjugation.point_represents (weightCoordinate a b) (radiusNumerator a) b hb representation)) representation

private theorem exponent_fixed (p N a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] point (ap2 exponentF p (exponentData N (weightCoordinate a b))) ≐
      ap2 exponentF p (exponentData N (weightCoordinate a b)) :=
  product_fixed logExponentF constantF p (negativeLogData N) (weightCoordinate a b)
    (negative_log_fixed _ N) (constant_fixed _ _ (coordinate_fixed a b hb))

private theorem conjugate_exponent (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNameConjugation.nameF exponentF) exponentF
      (exponentData N (weightCoordinate a b)) (exponentData N (weightCoordinate a b)) := by
  let x := exponentData N (weightCoordinate a b); have hx := exponent_regular N (weightCoordinate a b) hN
  refine GaussianNameConjugation.equal_samples_cross _ _ x x (GaussianNameConjugation.regular _ _ hx) hx (.allI ?_)
  simpa only [GaussianNameConjugation.pointwiseEqual, Syn.shift, x, weightCoordinate,
    RawCharacterNamedAnchorExponential.subst_exponentData, GaussianDominantPairAlgebra.subst_radiusPoint] using
    (GaussianNameConjugation.sample_at exponentF (var 0) (exponentData (Syn.shift N) (weightCoordinate (Syn.shift a) (Syn.shift b)))).eqTrans
      (exponent_fixed (var 0) (Syn.shift N) (Syn.shift a) (Syn.shift b) (Order.shift_one_le hb))

private theorem conjugate_weight (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNameConjugation.nameF nameF) nameF (weightData N a b) (weightData N a b) :=
  let x := exponentData N (weightCoordinate a b); let R := exponentRadius N a b
  let hx := exponential_input _ _ (exponent_regular N (weightCoordinate a b) hN)
  cross_trans _ _ _ _ _ _ (GaussianNameConjugation.exponential_cross exponentF R x hx)
    (GaussianExponentialRadiusIndependence.independent_radii_proper (GaussianNameConjugation.nameF exponentF) exponentF R R x x
      (GaussianNameConjugation.exponential_input exponentF R x hx) hx (conjugate_exponent N a b hN hb))

private theorem coordinate_double (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qadd (weightCoordinate a (b*two)) (weightCoordinate a (b*two)) ≐ weightCoordinate a b :=
  let h := weightCoordinate a (b*two); let u := radiusNumerator a; let hE := positive_product _ _ hb (le_succ_self one)
  let half := radius_represents a (b*two) hE
  canonical_unique _ _ _ _ (GaussianRationalHorner.qadd_canonical _ _) (GaussianRationalHorner.ofGaussian_canonical _ _ hb) hE
    (represents_congr (.eqRefl _)
      (show Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add u u) (ComplexLogarithmRemainder.scale two u) by
        apply GaussianRootAlgebra.equal_of_values <;>
          simp only [GaussianRootAlgebra.re_add,GaussianRootAlgebra.im_add,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale] <;>
          ipra_simps <;> ring)
      (.eqRefl _) (GaussianRationalHorner.qadd_represents h h u u (b*two) hE half half))
    (GaussianRationalSyntheticDivision.rescale_to (weightCoordinate a b) u b two (b*two) (radius_represents a b hb) (.eqRefl _))

/-- Exact nonnegative observations of the same object exponential. -/
theorem positive_cross (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent positiveF nameF (positiveData N a b) (weightData N a b) :=
  let h := weightCoordinate a (b*two); let x := weightData N a (b*two); let hx := name_regular N h hN
  GaussianNameEquivalence.cross_data_congr _ _ _ _ _ _ (.eqRefl _)
    (show Γ ⊢[PRAAx] data N (qadd h h) ≐ data N (weightCoordinate a b) by
      ipra_congr (data (var 0) (var 1) : PTm 2) with [.eqRefl _, coordinate_double a b hb])
    (cross_trans _ _ _ _ _ _
      (GaussianGammaAdjacentCutoff.multiply_cross nameF nameF (GaussianNameConjugation.nameF nameF) nameF x x x x
        hx hx (GaussianNameConjugation.regular _ _ hx) hx (cross_refl _ _ hx)
        (conjugate_weight N a (b*two) hN (positive_product _ _ hb (le_succ_self one))))
      (exponential_add N h h hN))

theorem positive_regular (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN positiveF (positiveData N a b) :=
  square_regular nameF (weightData N a (b*two)) (name_regular N (weightCoordinate a (b*two)) hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterPositiveExponential
