import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalDistributivity
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveDifferences
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Uniform Gaussian rational averages and their real parts -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianRealMeans

open_ipra
open GaussianRationalDistributivity (qmul_sub)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianPositiveRealArithmetic (positive positive_congr positive_embed positive_multiply)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowFirst columnFirst)
open GaussianRationalHorner (positive_product qmul canonical ofGaussian_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natScale natScale_as_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight subst_weight weight_repetition constantBody constant_sum)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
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

/-- The common weight of an average multiplied by its length is one. -/
theorem unit_weight_mul_natural (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (weight one one N) (naturalPoint N) ≐ GaussianRationalReciprocal.qone := by
  have hOne : Γ ⊢[PRAAx] weight one one one ≐ GaussianRationalReciprocal.qone :=
    (unit_weight one (le_refl one)).eqSymm.eqTrans RationalGaussianEmbedding.embed_one
  have w : Γ ⊢[PRAAx] weight one one N ≐ weight one one (N*one) := by
    ipra_congr (weight one one (var 0) : PTm 1) with [(Common.mul_one_right N).eqSymm]
  exact (qmul_congr w (.eqRefl _)).eqTrans
    ((weight_repetition one one N one (le_refl one) hN (le_refl one)).eqTrans hOne)

theorem scaled_constant (q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] qmul (weight one one N) (natScale N q) ≐ q := by
  have eq := unit_weight_mul_natural N hN
  exact (qmul_congr (.eqRefl _) (natScale_as_product N q)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr eq (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right q hq))))

/-- If the sum over rows equals the sum of a constant row value, averaging
the transposed sum recovers that value in its canonical representation. -/
theorem average_columns {T : PTm 3} {J N x q : PTm n}
    (rows : Γ ⊢[PRAAx] rowFirst T J N x ≐ sum constantBody J q)
    (hj : Γ ⊢[PRAAx] le one J) (hq : Γ ⊢[PRAAx] canonical q) :
    Γ ⊢[PRAAx] qmul (weight one one J) (columnFirst T J N x) ≐ q := by
  have e := (GaussianRationalFubini.fubini T J N x).eqSymm.eqTrans (rows.eqTrans (constant_sum q J))
  exact (qmul_congr (.eqRefl _) e).eqTrans (scaled_constant q J hj hq)

theorem normalize (G a x : PTm n) (hg : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint (G*a)) x)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (qmul (weight one one G) x)) := by
  have hw := positive_congr (unit_weight G hg)
    (positive_embed _ (GaussianRationalL1.nonnegative_of_representation _ _ _ hg (fraction_represents one G hg)))
  have price : Γ ⊢[PRAAx] qmul (weight one one G) (naturalPoint (G*a)) ≐ naturalPoint a := by
    refine (qmul_congr (.eqRefl _) ((natural_point_mul G a).eqSymm.eqTrans
      (natScale_as_product G (naturalPoint a)).eqSymm)).eqTrans ?_
    exact scaled_constant _ _ hg (ofGaussian_canonical _ _ (le_refl _))
  exact positive_congr ((qmul_sub _ _ _).eqTrans (qsub_congr price (.eqRefl _)))
    (positive_multiply _ _ hw h)

theorem real_weight (q M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qmul (weight one one M) (embed (fstT q)) ≐
      embed (fstT (qmul (weight one one M) q)) := by
  have w := (unit_weight M hM).eqSymm
  refine (qmul_commutative _ _).eqTrans ((qmul_congr (.eqRefl _) w).eqTrans ?_)
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ?_)
  exact (real_product _ _).eqSymm.eqTrans
    (congrFst ((qmul_congr (.eqRefl _) w.eqSymm).eqTrans (qmul_commutative _ _)))

#print axioms unit_weight
#print axioms scaled_constant
#print axioms average_columns
#print axioms normalize
#print axioms real_weight

end LeanProofs.IPRA.Analysis.GaussianRealMeans
