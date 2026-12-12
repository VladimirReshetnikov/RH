import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselSquares

/-! Clear the denominator of a pointwise metric estimate in
the real order used by the finite energy calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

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
open GaussianRootAlgebra (re_mul im_mul re_sub im_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_square (z a : PTm n) :
    Γ ⊢[PRAAx] represents (qmul (naturalPoint a) (square z))
      (RationalGaussianEmbedding.native (ZT.ofNat (a*normSq (rawGaussian z)))) (rawDen z*rawDen z) := by
  have hd := raw_den_positive (Γ := Γ) z
  refine represents_congr (.eqRefl _) ?_ (one_mul _)
    (GaussianRationalHorner.qmul_represents _ _ _ _ _ _ (le_refl one)
      (Common.one_le_mul _ _ hd hd) (natural_point_represents a) (square_value z))
  apply equal_of_values <;> simp only [re_mul,im_mul,re_scale,im_scale,re_one,im_one,
    RationalGaussianEmbedding.native,eval_re_code,eval_im_code,ZT.toZ_ofNat,Q.mk_mul,Q.mk_zero,
    map_mul,map_zero] <;> ring

theorem cost_of_radius (z A B : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded z A B) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (A*A)) (qmul (naturalPoint (B*B)) (square z))) := by
  let D := rawDen z*rawDen z
  let N := B*B*normSq (rawGaussian z)
  let M := A*A*D
  have hd := raw_den_positive (Γ := Γ) z
  have hd2 := Common.one_le_mul _ _ hd hd
  have leq : Γ ⊢[PRAAx] le N M :=
    GaussianRationalMetric.bounded_to_cleared _ _ _ _ _ hd hb (raw_represents z) h
  have read := GaussianRationalMetric.qsub_represents _ _ _ _ _ hd2
    (natural_at (A*A) _) (scaled_square z (B*B))
  refine GaussianPositiveRealArithmetic.positive_from_representation _ (monus M N) D
    (qsub_canonical _ _) hd2 (represents_congr (.eqRefl _) ?_ (.eqRefl _) read)
  have e := natEq (eq_add_of_le leq)
  apply equal_of_values <;> simp only [re_sub,im_sub,RationalGaussianEmbedding.native,
    eval_re_code,eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  · simp only [Q.mk_add,map_add] at e
    linear_combination e
  · ring

#print axioms scaled_square
#print axioms cost_of_radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
