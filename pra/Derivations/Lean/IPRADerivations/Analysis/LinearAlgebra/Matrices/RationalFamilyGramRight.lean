import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGram

/-! # Action of a symmetric matrix on the right family of a cross Gram matrix -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd matMul_zero_right)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner subst_hsNormSq
  hsInner_congr_matEq hsInner_add_right hsInner_scale_right hsInner_symm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (matTrace matTrace_zero matTrace_congr_matEq matTrace_mul_cyclic)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (add_congr multiply_congr)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data subst_weighted)
open RationalFiniteSum (sum subst_sum sum_succ sum_ext termwiseEq subst_term)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalRowSpanGaussianEmbedding (column_body_at)
open GaussianRationalRowSpan (subst_columnData)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalDivision (multiply_rationalEq_congr)
open RationalSymmetricFactorization (symmetric_at)

theorem right_entry (X : PTm 2) (G H x : PTm n) {Y Z : PTm 2} {M s N y z i j : PTm n}
    (h : Γ ⊢[PRAAx] mixes Y Z M s N y z) (sym : Γ ⊢[PRAAx] symmetric M N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (cross X Z G H s N x z) i j ≐
      cell (matMul (cross X Y G H s N x y) M N N N) i j := by
  refine (cross_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (hsInner_congr_matEq (matEq_refl _ _ _) (mix_at h hj)).eqTrans ?_
  refine (weighted_inner _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hk] with [sym,hi,hj] using [subst_symmetric,subst_rationalEq,subst_term,
    subst_columnData,subst_entry,subst_cross,subst_testData,subst_pairT,subst_inst2]
  apply rationalEq_of_eq
  refine (test_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (column_body_at _ _ _ _).eqSymm
  refine (RationalAlgebra.multiply_commutative _ _).eqTrans ?_
  exact multiply_rationalEq_congr (rationalEq_of_eq (cross_at _ _ _ _ _ _ _ hi hk).eqSymm)
    (rationalEq_trans (rationalEq_of_eq (row_at _ _ _)) (symmetric_at sym hj hk))

theorem right_action (X : PTm 2) (G H x : PTm n) {Y Z : PTm 2} {M s N y z : PTm n}
    (h : Γ ⊢[PRAAx] mixes Y Z M s N y z) (sym : Γ ⊢[PRAAx] symmetric M N) :
    Γ ⊢[PRAAx] matEq (cross X Z G H s N x z) (matMul (cross X Y G H s N x y) M N N N) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h,sym] using [subst_mixes,subst_symmetric,subst_rationalEq,
    subst_cell,subst_cross,subst_matMul]
  exact rationalEq_of_eq (right_entry _ _ _ _ h sym hi hj)

#print axioms right_action

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
