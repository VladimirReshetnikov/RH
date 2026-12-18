import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Taking real parts of uniform Gaussian rational averages -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianRealMeans

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation embed_multiply)
open RationalGaussianRealPart (embed_congr real_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_weight (M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] embed (fraction one M) ≐ weight one one M := by
  unfold weight
  have rep := GaussianRationalHorner.ofGaussian_represents (Γ := Γ)
    (ComplexLogarithmRemainder.scale one ComplexLogarithmRemainder.oneCode) (one*M)
    (positive_product _ _ (le_refl one) hM)
  refine GaussianRationalHorner.canonical_unique _ _ _ M (embed_canonical _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ (positive_product _ _ (le_refl one) hM)) hM
    (embed_from_representation _ _ _ (fraction_represents one M hM))
    (GaussianRationalHorner.represents_congr (.eqRefl _) ?_ (one_mul M) rep)
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [RationalGaussianEmbedding.native, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one, ComplexLogarithmRemainder.eval_re_code,
      ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;> ipra_simps <;> ring

theorem real_weight (q M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qmul (weight one one M) (embed (fstT q)) ≐
      embed (fstT (qmul (weight one one M) q)) := by
  have w := (unit_weight M hM).eqSymm
  refine (qmul_commutative _ _).eqTrans ((qmul_congr (.eqRefl _) w).eqTrans ?_)
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ?_)
  exact (real_product _ _).eqSymm.eqTrans
    (congrFst ((qmul_congr (.eqRefl _) w.eqSymm).eqTrans (qmul_commutative _ _)))

#print axioms unit_weight
#print axioms real_weight

end LeanProofs.IPRA.Analysis.GaussianRealMeans
