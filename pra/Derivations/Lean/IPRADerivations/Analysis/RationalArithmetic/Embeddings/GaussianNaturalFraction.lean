import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-!
# Embedding a ratio of natural numbers in the Gaussian rationals

Scaling the unit by the numerator and coding the numerator on the real
axis give the same point at every positive denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNaturalFraction

open_ipra
open ComplexLogarithmRemainder (scale oneCode)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr radius_multiply)
open GaussianRationalHorner (ofGaussian canonical_unique represents_congr positive_product qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone qone_canonical)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product natScale_add)
open GaussianRootAlgebra (equal_of_values)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fraction (a b : PTm n) : PTm n := ofGaussian (scale a oneCode) b
ipra_subst fraction

theorem scalar_represents (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (fraction a b)) (ZT.ofNat a) b := by
  apply GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (GaussianRationalHorner.ofGaussian_represents (scale a oneCode) b hb).andE₁
  apply ZT.derive
  simp only [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one,ZT.toZ_ofNat]
  ring

theorem fraction_is_radius_point (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] fraction a b ≐ radiusPoint a b := by
  apply canonical_unique _ _ (radiusNumerator a) b
    (GaussianRationalHorner.ofGaussian_canonical _ _ hb) (GaussianRationalHorner.ofGaussian_canonical _ _ hb) hb
    (hrv := radius_represents a b hb)
  apply represents_congr (.eqRefl _) _ (.eqRefl _)
    (GaussianRationalHorner.ofGaussian_represents (scale a oneCode) b hb)
  apply equal_of_values
  all_goals
    simp only [radiusNumerator, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
    try ipra_simps
    ring

theorem natural_radius (a : PTm n) :
    Γ ⊢[PRAAx] naturalPoint a ≐ radiusPoint a one :=
  fraction_is_radius_point a one (le_refl one)

theorem fraction_bound (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (fraction a b) a b :=
  GaussianRationalReciprocal.bound_congr (fraction_is_radius_point a b hb).eqSymm
    (.eqRefl _) (.eqRefl _) (GaussianDominantPairAlgebra.radius_bounded a b hb)

theorem fraction_power (a b k : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianRationalReciprocal.power (fraction a b) k ≐ radiusPoint (pw a k) (pw b k) :=
  (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl k) (fraction_is_radius_point a b hb)).eqTrans
    (GaussianDominantPairAlgebra.radius_power a b k hb)

/-- Normalizing the scalar first gives the same canonical real point. -/
theorem radius_embedding (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] embed (GaussianEuclideanDistanceName.fraction a b) ≐ radiusPoint a b :=
  canonical_unique _ _ (radiusNumerator a) b (embed_canonical _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ hb) hb
    (embed_from_representation _ (ZT.ofNat a) b (RationalIntegerNormalization.normalize_preserves_value _ _ hb))
    (radius_represents a b hb)

theorem fraction_embedding (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] embed (GaussianEuclideanDistanceName.fraction a b) ≐ fraction a b :=
  (radius_embedding a b hb).eqTrans (fraction_is_radius_point a b hb).eqSymm

theorem scalar_power_embedding (a b k : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianRationalReciprocal.power (fraction a b) k ≐
      embed (RationalNonnegativePowers.power a b k) :=
  (fraction_power a b k hb).eqTrans
    (radius_embedding _ _ (GaussianPolynomialPerturbation.power_positive b k hb)).eqSymm

theorem natScale_at_radius (k v : PTm n) :
    Γ ⊢[PRAAx] natScale k v ≐ qmul (radiusPoint k one) v :=
  (natScale_as_product k v).eqTrans (qmul_congr (natural_radius k) (.eqRefl v))

theorem radius_scale_left (m A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qmul (radiusPoint m one) (radiusPoint A B) ≐ radiusPoint (m*A) B :=
  (radius_multiply m one A B (le_refl one) hB).eqTrans (radius_congr (.eqRefl _) (one_mul B))

theorem scaled_radius (m A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] natScale m (radiusPoint A B) ≐ radiusPoint (m*A) B :=
  (natScale_at_radius m _).eqTrans (radius_scale_left m A B hB)

theorem radius_add_same (A C B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qadd (radiusPoint A B) (radiusPoint C B) ≐ radiusPoint (A+C) B := by
  have read (a : PTm n) : Γ ⊢[PRAAx] natScale a (radiusPoint one B) ≐ radiusPoint a B :=
    (scaled_radius a one B hB).eqTrans (radius_congr (Common.mul_one_right a) (.eqRefl _))
  exact (qadd_congr (read A).eqSymm (read C).eqSymm).eqTrans
    ((natScale_add A C _).eqSymm.eqTrans (read (A+C)))

theorem diagonal_point (A : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] radiusPoint A A ≐ qone :=
  (fraction_is_radius_point A A hA).eqSymm.eqTrans
    (canonical_unique _ _ (scale A oneCode) A (GaussianRationalHorner.ofGaussian_canonical _ _ hA)
      qone_canonical hA (GaussianRationalHorner.ofGaussian_represents _ _ hA)
      (GaussianRationalReciprocal.qone_represents_scaled A))

theorem radius_rescale (A B c : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] radiusPoint (A*c) (B*c) ≐ radiusPoint A B :=
  (radius_multiply A B c c hB hc).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (diagonal_point c hc)).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical _ _ hB)))

theorem clear_radius (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qmul (radiusPoint B one) (radiusPoint A B) ≐ radiusPoint A one :=
  (radius_multiply B one A B (le_refl one) hB).eqTrans
    ((radius_congr (mul_comm B A) (.eqRefl _)).eqTrans (radius_rescale A one B (le_refl one) hB))

/-- Clear the denominator when the multiplier is sampled as a natural scale. -/
theorem clear_natural (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qmul (naturalPoint B) (radiusPoint A B) ≐ naturalPoint A :=
  (qmul_congr (natural_radius B) (.eqRefl _)).eqTrans
    ((clear_radius A B hB).eqTrans (natural_radius A).eqSymm)

theorem radius_reciprocal (a b : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (radiusPoint b a) (radiusPoint a b) ≐ qone :=
  (radius_multiply b a a b ha hb).eqTrans
    ((radius_congr (mul_comm b a) (.eqRefl _)).eqTrans (diagonal_point (a*b) (positive_product a b ha hb)))

#print axioms radius_add_same
#print axioms radius_rescale
#print axioms radius_reciprocal
#print axioms scalar_power_embedding
#print axioms fraction_embedding
#print axioms fraction_power
#print axioms fraction_bound
#print axioms fraction_is_radius_point
#print axioms scalar_represents

end LeanProofs.IPRA.Analysis.GaussianNaturalFraction

namespace LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithm
export GaussianNaturalFraction (fraction subst_fraction scalar_represents)
end LeanProofs.IPRA.Analysis.GaussianPositiveRationalLogarithm

namespace LeanProofs.IPRA.Analysis.GaussianEulerDecayFactorBounds
export GaussianNaturalFraction (fraction_is_radius_point)
end LeanProofs.IPRA.Analysis.GaussianEulerDecayFactorBounds
