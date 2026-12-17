import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank

/-! # Right inverses and full row rank under tensoring with the identity

Transpose the computed left inverse of the transpose to get a section.
Conversely, a rational one-sided inverse gives full computed rank because
its embedded product is an identity. Copying either factor on a separate
index preserves that certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open RationalMatrixAlgebra
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose transpose_matMul)
open RationalBlockTriangular (transpose_identityMat)
open RationalKroneckerProduct (matKron product_id_right matKron_congr_matEq matKron_id)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape subst_matrix)
open RationalGaussianEmbedding (embed embed_equal embed_congr embed_one embed_zero)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRankKernelComparison (rank_le_rank_of_null_inclusion)
open GaussianRationalRankNullityCriterion (rank_bound)
open GaussianRationalTransposeRank (identity_rank)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta delta_canonical subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianTranslatedNonconstant (recode_congr recode_eq subst_recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V R b s : PTm n}

def rightInverse (V b s : PTm n) :=
  transpose (leftInverse (transpose V b s) s b) b s

ipra_subst rightInverse [subst_transpose,subst_leftInverse]

theorem transpose_inverse
    (h : Γ ⊢[PRAAx] matEq (matMul V R b s b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (transpose R s b) (transpose V b s) b s b) (identityMat b) b b :=
  matEq_trans (matEq_symm (transpose_matMul V R b s b))
    (matEq_trans (transpose_congr_matEq h) (transpose_identityMat b))

theorem right_inverse (V b s : PTm n) (h : Γ ⊢[PRAAx] fullColumns (transpose V b s) s b) :
    Γ ⊢[PRAAx] matEq (matMul V (rightInverse V b s) b s b) (identityMat b) b b :=
  matEq_trans (matMul_congr_left _ b s b (matEq_symm (transpose_transpose V b s)))
    (transpose_inverse (left_inverse _ _ _ h))

private theorem identity_entry {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] embed (cell (identityMat b) i j) ≐ delta i j := by
  ipra_cases (eq_or_ne i j) as [eq,ne] with [hi,hj]
  · exact (embed_congr (identityMat_diag b i j hi hj eq)).eqTrans
      (embed_one.eqTrans (delta_equal i j eq).eqSymm)
  · exact (embed_congr (identityMat_off b i j hi hj ne)).eqTrans
      (embed_zero.eqTrans (delta_unequal i j ne).eqSymm)

theorem embedded_identity
    (h : Γ ⊢[PRAAx] matEq (matMul V R b s b) (identityMat b) b b) :
    Γ ⊢[PRAAx] identityCells (rightMap (matrix V b s) (matrix R s b) b s b) b := by
  unfold identityCells identityRow
  ipra_enter [hi,hj] with [h] using [subst_matEq,subst_matMul,subst_identityMat,subst_cell,
    subst_recode,subst_delta,subst_rightMap,subst_matrix]
  have entry := (embed_equal _ _ (matEq_at h hi hj)).eqTrans (identity_entry hi hj)
  have prod := (matMul_cell_rightMap _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans entry
  exact (recode_congr prod).eqTrans (recode_eq _ (delta_canonical _ _))

theorem full_of_left_inverse
    (h : Γ ⊢[PRAAx] matEq (matMul R V b s b) (identityMat b) b b) :
    Γ ⊢[PRAAx] fullColumns V s b := by
  have id := identity_rank _ b (right_map_shape _ _ _ _ _) (embedded_identity h)
  refine le_antisymm (rank_bound _ _ _) (le_congr id (.eqRefl _)
    (rank_le_rank_of_null_inclusion _ _ _ _ _ (right_map_shape _ _ _ _ _) (matrix_shape _ _ _) ?_))
  ipra_enter [hv] using [subst_matrix,subst_rightMap]
  exact left_map_preserves_null _ _ _ _ _ _ hv

theorem full_of_right_inverse
    (h : Γ ⊢[PRAAx] matEq (matMul V R b s b) (identityMat b) b b) :
    Γ ⊢[PRAAx] fullColumns (transpose V b s) s b :=
  full_of_left_inverse (transpose_inverse h)

theorem right_inverse_id_right (N : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul V R b s b) (identityMat b) b b) :
    let I := identityMat N
    Γ ⊢[PRAAx] matEq (matMul (matKron V I b s N N) (matKron R I s b N N) (b*N) (s*N) (b*N))
      (identityMat (b*N)) (b*N) (b*N) :=
  matEq_trans (product_id_right V R b s b N)
    (matEq_trans (matKron_congr_matEq h (matEq_refl _ _ _)) (matKron_id b N))

theorem full_rows_id_right (N : PTm n) (h : Γ ⊢[PRAAx] fullColumns (transpose V b s) s b) :
    Γ ⊢[PRAAx] fullColumns (transpose (matKron V (identityMat N) b s N N) (b*N) (s*N))
      (s*N) (b*N) :=
  full_of_right_inverse (right_inverse_id_right N (right_inverse V b s h))

theorem full_columns_id_right (N : PTm n) (h : Γ ⊢[PRAAx] fullColumns V b s) :
    Γ ⊢[PRAAx] fullColumns (matKron V (identityMat N) b s N N) (b*N) (s*N) :=
  full_of_left_inverse (right_inverse_id_right N (left_inverse V b s h))

#print axioms right_inverse
#print axioms full_of_right_inverse
#print axioms right_inverse_id_right
#print axioms full_rows_id_right
#print axioms full_columns_id_right

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
