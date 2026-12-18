import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurRatio
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGramPrefix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Determinant comparison on an arbitrary subspace

Complete the rectangular matrix once in the smaller metric.
The same squared change of basis determinant appears on both sides
of the leading block inequality, so it cancels exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalSchurRatio

open_ipra
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalArgmin (rationalEq rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockMatrices (subMat subst_subMat)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl rationalEq_symm rationalEq_of_eq rationalEq_trans)
open RationalFullRankSolver (fullColumns gram_of_rank)
open RationalGramPrefix (metric_gram_prefix)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_metricGram rationalLE_cancel_pos_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalOrthogonalBasis (positive_square_of_nonzero completeBasis completeBasis_rank_eq_m
  completeBasis_nonzero_det matEq_gramMatrix_metricGram)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H V m r : PTm n}

theorem principal (hr : Γ ⊢[PRAAx] le r m)
    (sg : Γ ⊢[PRAAx] symmetric G m) (sh : Γ ⊢[PRAAx] symmetric H m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (h : Γ ⊢[PRAAx] loewnerLe G H m) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant (subMat H zero zero r r) r) (determinant G m))
      (multiply (determinant (subMat G zero zero r r) r) (determinant H m)) := by
  have e := eq_add_of_le hr
  ipra_rw [e] at sg using [subst_symmetric]
  ipra_rw [e] at sh using [subst_symmetric]
  ipra_rw [e] at pg using [subst_positivePivots]
  ipra_rw [e] at h using [subst_loewnerLe]
  ipra_rw [e] using [RationalArgmin.subst_rationalLE,subst_multiply,subst_determinant,subst_subMat]
  exact leading_block sg sh pg h

private theorem change {B : PTm n} (A C : PTm n) (hr : Γ ⊢[PRAAx] le r m)
    (pref : Γ ⊢[PRAAx] matEq (subMat B zero zero m r) V m r) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (subMat (metricGram C B m m) zero zero r r) r)
        (determinant (metricGram A B m m) m))
      (multiply (multiply (determinant B m) (determinant B m))
        (multiply (determinant A m) (determinant (metricGram C V m r) r))) := by
  let x := determinant (metricGram C V m r) r
  let y := determinant A m
  let z := multiply (determinant B m) (determinant B m)
  have left := determinant_congr_matEq _ _ r (matEq_trans (metric_gram_prefix C B m m r hr)
    (metricGram_congr_matEq (matEq_refl _ _ _) pref))
  have right := rationalEq_trans (Γ := Γ)
    (determinant_congr_matEq _ _ m (matEq_symm (matEq_gramMatrix_metricGram A B m)))
    (RationalDeterminantGramMatrix.determinant_gram A B m)
  refine rationalEq_trans (rationalEq_multiply_congr left right) (rationalEq_of_eq ?_)
  exact (multiply_associative x y z).eqSymm.eqTrans ((multiply_commutative _ _).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl z) (multiply_commutative x y)))

theorem compression (sg : Γ ⊢[PRAAx] symmetric G m) (sh : Γ ⊢[PRAAx] symmetric H m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (h : Γ ⊢[PRAAx] loewnerLe G H m)
    (hv : Γ ⊢[PRAAx] positivePivots (metricGram G V m r) r) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant G m) (determinant (metricGram H V m r) r))
      (multiply (determinant H m) (determinant (metricGram G V m r) r)) := by
  let B := completeBasis G V m r
  have basis := completeBasis_rank_eq_m G V m r sg pg hv
  have hr : Γ ⊢[PRAAx] le r m := le_congr (.eqRefl _) basis.andE₂.andE₁.eqSymm (le_add_right _ _)
  have pref := basis.andE₂.andE₂.andE₂.andE₁
  have cmp := principal hr (metricGram_symmetric G B m m sg) (metricGram_symmetric H B m m sh)
    basis.andE₂.andE₂.andE₁ (loewnerLe_metricGram G H B m m h)
  have pos := positive_square_of_nonzero (completeBasis_nonzero_det G V m r sg pg hv)
  exact rationalLE_cancel_pos_left pos
    (rationalLE_of_rationalEq (change G H hr pref) (change H G hr pref) cmp)

theorem compression_of_full (sg : Γ ⊢[PRAAx] symmetric G m) (sh : Γ ⊢[PRAAx] symmetric H m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (h : Γ ⊢[PRAAx] loewnerLe G H m)
    (hv : Γ ⊢[PRAAx] fullColumns V m r) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant G m) (determinant (metricGram H V m r) r))
      (multiply (determinant H m) (determinant (metricGram G V m r) r)) :=
  compression sg sh pg h (gram_of_rank _ _ _ _ sg pg hv)

#print axioms principal
#print axioms compression
#print axioms compression_of_full

end LeanProofs.IPRA.Analysis.RationalSchurRatio
