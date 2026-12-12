import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReplacement

/-! Read a squared norm on the common rational denominator.
The nonnegative real order used by the trace estimate gives
an ordinary metric bound on the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd represents represents_congr)
open GaussianRationalMetric (bounded qsub subst_qsub qsub_canonical)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_natural subst_positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRootAlgebra (re_scale im_scale re_one im_one equal_of_values)
open ComplexLogarithmRemainder (eval_re_code eval_im_code normSq)
open RationalGaussianEmbedding (embed_from_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def square (z : PTm n) := qmul (point z) z

ipra_subst square

theorem square_value (z : PTm n) :
    Γ ⊢[PRAAx] represents (square z) (RationalGaussianEmbedding.native (ZT.ofNat (normSq (rawGaussian z)))) (rawDen z*rawDen z) := by
  have e := (qmul_commutative (Γ := Γ) (point z) z).eqTrans
    (GaussianRationalNormSquareTransport.actual_squared_norm z)
  exact represents_congr e.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
    (embed_from_representation _ _ _ (GaussianRationalMetric.qnormSq_represents _ _ _
      (raw_den_positive z) (raw_represents z)))

theorem square_positive (z : PTm n) : Γ ⊢[PRAAx] positive (square z) :=
  GaussianPositiveRealArithmetic.positive_from_representation _ _ _
    (GaussianRationalHorner.qmul_canonical _ _)
    (Common.one_le_mul _ _ (raw_den_positive z) (raw_den_positive z)) (square_value z)

theorem natural_at (a D : PTm n) :
    Γ ⊢[PRAAx] represents (naturalPoint a) (RationalGaussianEmbedding.native (ZT.ofNat (a*D))) D := by
  refine represents_congr (.eqRefl _) ?_ (one_mul D)
    (GaussianRationalHorner.represents_rescale _ _ _ D (natural_point_represents a))
  apply equal_of_values <;> simp only [re_scale,im_scale,re_one,im_one,RationalGaussianEmbedding.native,
    eval_re_code,eval_im_code,ZT.toZ_ofNat,Q.mk_mul,Q.mk_zero,map_mul,map_zero] <;> ring

theorem real_read (x a D : PTm n) (h : Γ ⊢[PRAAx] represents x (RationalGaussianEmbedding.native (ZT.ofNat a)) D) :
    Γ ⊢[PRAAx] SpreadRealTrace.reads x (ZT.ofNat a) D := by
  refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _) h.andE₁
  apply ZT.derive
  simp only [RationalGaussianEmbedding.native,eval_re_code]

theorem radius_of_square (z a K : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (square z)))
    (hk : Γ ⊢[PRAAx] le a (K*K)) :
    Γ ⊢[PRAAx] bounded z K one := by
  have hd := raw_den_positive (Γ := Γ) z
  have e := SpreadRealTrace.compare _ _ _ _ _ (Common.one_le_mul _ _ hd hd)
    (real_read _ _ _ (natural_at a _)) (real_read _ _ _ (square_value z)) h
  dsimp only [zle,ZT.ofNat] at e
  apply GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hd (le_refl one) (raw_represents z)
  have f := le_congr (add_zero _) (add_zero _) e
  exact le_congr ((congrMul (one_mul one) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
    (.eqRefl _) (le_trans f (mul_le_mul_right (rawDen z*rawDen z) hk))

#print axioms square_value
#print axioms square_positive
#print axioms radius_of_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
