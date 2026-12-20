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
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner (ofGaussian canonical_unique represents_congr)
open GaussianRationalNaturalScale (naturalPoint)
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
