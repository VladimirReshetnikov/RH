import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRealComparison
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! Read squared magnitudes using any positive denominator, without normalizing
the numerator or separating the two possible signs of a real coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.Analysis.GaussianSquareReading

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ComplexLogarithmRemainder (eval_re_code eval_im_code normSq)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents radius_multiply)
open GaussianNaturalFraction (natural_radius)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul qmul_canonical canonical_unique ofGaussian_canonical represents represents_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootAlgebra (re_scale im_scale re_one im_one equal_of_values)
open RationalGaussianEmbedding (native embed_from_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q g E : PTm n}

theorem square_represents (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q g E) :
    Γ ⊢[PRAAx] represents (qmul (point q) q) (native (ZT.ofNat (normSq g))) (E*E) := by
  have e := (qmul_commutative (Γ := Γ) (point q) q).eqTrans
    (GaussianRationalNormSquareTransport.actual_squared_norm q)
  exact represents_congr e.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
    (embed_from_representation _ _ _ (GaussianRationalMetric.qnormSq_represents _ _ _ hE hq))

theorem square_as_radius (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] represents q g E) :
    Γ ⊢[PRAAx] qmul (point q) q ≐ radiusPoint (normSq g) (E*E) := by
  have h := Common.one_le_mul _ _ hE hE
  exact canonical_unique _ _ _ _ (qmul_canonical _ _) (ofGaussian_canonical _ _ h) h
    (square_represents hE hq) (radius_represents _ _ h)

theorem scaled_square_represents (d : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] represents q g E) :
    Γ ⊢[PRAAx] represents (qmul (naturalPoint d) (qmul (point q) q))
      (native (ZT.ofNat (d*normSq g))) (E*E) := by
  have hd := Common.one_le_mul _ _ hE hE
  have eq := (qmul_congr (natural_radius d) (square_as_radius hE hq)).eqTrans
    ((radius_multiply d one _ _ (le_refl one) hd).eqTrans (radius_congr (.eqRefl _) (one_mul _)))
  exact represents_congr eq.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _) (radius_represents _ _ hd)

theorem square_natural {a : ZT n} (hp : Γ ⊢[PRAAx] point q ≐ q)
    (h : Γ ⊢[PRAAx] represents q (native a) one) :
    Γ ⊢[PRAAx] qmul q q ≐ naturalPoint (zabs a*zabs a) :=
  (qmul_congr hp.eqSymm (.eqRefl q)).eqTrans
    ((square_as_radius (le_refl one) h).eqTrans
      ((radius_congr (RationalGaussianEmbedding.native_square a) (one_mul one)).eqTrans (natural_radius _).eqSymm))

theorem natural_at (a D : PTm n) :
    Γ ⊢[PRAAx] represents (naturalPoint a) (RationalGaussianEmbedding.native (ZT.ofNat (a*D))) D := by
  refine represents_congr (.eqRefl _) ?_ (one_mul D)
    (GaussianRationalHorner.represents_rescale _ _ _ D (natural_point_represents a))
  apply equal_of_values <;> simp only [re_scale,im_scale,re_one,im_one,RationalGaussianEmbedding.native,
    eval_re_code,eval_im_code,ZT.toZ_ofNat,Q.mk_mul,Q.mk_zero,map_mul,map_zero] <;> ring

theorem real_read (x a D : PTm n) (h : Γ ⊢[PRAAx] represents x (RationalGaussianEmbedding.native (ZT.ofNat a)) D) :
    Γ ⊢[PRAAx] GaussianRealComparison.reads x (ZT.ofNat a) D := by
  refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _) h.andE₁
  apply ZT.derive
  simp only [RationalGaussianEmbedding.native,eval_re_code]

theorem numerator_le_of_positive_sub {x B a D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] represents x (native (ZT.ofNat a)) D)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint B) x)) :
    Γ ⊢[PRAAx] le a (B*D) := by
  have e := GaussianRealComparison.compare _ _ _ _ _ hD
    (real_read _ _ _ (natural_at B _)) (real_read _ _ _ hx) h
  dsimp only [zle, ZT.ofNat] at e
  exact le_congr (add_zero _) (add_zero _) e

theorem box_of_positive_sub_represents {B d q g E : PTm n}
    (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] represents q g E)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint B) (qmul (naturalPoint d) (qmul (point q) q)))) :
    Γ ⊢[PRAAx] le (d * normSq g) (B * (E * E)) :=
  numerator_le_of_positive_sub (Common.one_le_mul _ _ hE hE) (scaled_square_represents d hE hq) h

#print axioms square_represents
#print axioms square_as_radius
#print axioms scaled_square_represents
#print axioms square_natural
#print axioms natural_at
#print axioms real_read
#print axioms numerator_le_of_positive_sub
#print axioms box_of_positive_sub_represents

end LeanProofs.IPRA.Analysis.GaussianSquareReading
