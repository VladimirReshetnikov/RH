import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGramRight

/-! # Action on the left family of a cross Gram matrix -/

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

theorem left_entry (X : PTm 2) (x : PTm n) {Y Z : PTm 2} {G H M s N y z i j : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] mixes Y Z M s N y z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (cross Z X G H s N z x) i j ≐
      cell (matMul M (cross Y X G H s N y x) N N N) i j := by
  have nz := symmetric_positive_nonzero H s hs hp
  refine (cross_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (hsInner_symm _ _ _ _ _ _ gs hs nz).eqTrans ?_
  refine (hsInner_congr_matEq (matEq_refl _ _ _) (mix_at h hi)).eqTrans ?_
  refine (weighted_inner _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hk] with [gs,hs,hp,hj] using [subst_symmetric,subst_positivePivots,subst_rationalEq,
    subst_term,subst_columnData,subst_entry,subst_cross,subst_testData,subst_pairT,subst_inst2]
  apply rationalEq_of_eq
  refine (test_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (column_body_at _ _ _ _).eqSymm
  exact multiply_congr (row_at _ _ _) ((hsInner_symm _ _ _ _ _ _ gs hs
    (symmetric_positive_nonzero _ _ hs hp)).eqTrans (cross_at _ _ _ _ _ _ _ hk hj).eqSymm)

theorem left_action (X : PTm 2) (x : PTm n) {Y Z : PTm 2} {G H M s N y z : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (h : Γ ⊢[PRAAx] mixes Y Z M s N y z) :
    Γ ⊢[PRAAx] matEq (cross Z X G H s N z x) (matMul M (cross Y X G H s N y x) N N N) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [gs,hs,hp,h] using [subst_mixes,subst_symmetric,subst_positivePivots,
    subst_rationalEq,subst_cell,subst_cross,subst_matMul]
  exact rationalEq_of_eq (left_entry _ _ gs hs hp h hi hj)

def pairing (X Y : PTm 2) (G H s N x y : PTm n) := matTrace (cross X Y G H s N x y) N

ipra_subst pairing [RationalMatrixTraceAndProjectors.subst_matTrace,subst_cross]

theorem projected_pairing {X Y : PTm 2} {G H M s N x y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (h : Γ ⊢[PRAAx] mixes X Y M s N x y) :
    Γ ⊢[PRAAx] pairing Y Y G H s N y y ≐ pairing Y X G H s N y x := by
  let A := cross X X G H s N x x
  have left := left_action X x gs hs hp h
  refine (matTrace_congr_matEq (right_action Y G H y h sym)).eqTrans ?_
  refine (matTrace_mul_cyclic _ _ _ _).eqTrans ?_
  apply matTrace_congr_matEq
  refine matEq_trans (matMul_congr_right M N N N left) ?_
  exact matEq_trans (matEq_symm (matMul_assoc M M A N N N N))
    (matEq_trans (matMul_congr_left A N N N idem) (matEq_symm left))

#print axioms projected_pairing

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
