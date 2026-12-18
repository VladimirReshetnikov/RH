import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTensor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIsometry

/-! # Interleave independent copies of a permutation action

The input is a list of N functions on M points. The output lists
the N values at each point. The corresponding action is the original
permutation matrix tensored on the right with the N by N identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalKroneckerProduct (matKron matKron_at matKron_id subst_matKron kron_quo_lt)
open RationalMatrixAlgebra
open RationalPermutationSum

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N i j z : PTm n} {p : PTm 2}

open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

def shuffle (M N : PTm n) := matrix interleave (M*N) (pairT M N)
ipra_subst shuffle [subst_matrix]

theorem shuffle_gram (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (M*N)) (shuffle M N) (M*N) (N*M))
      (identityMat (N*M)) (N*M) (N*M) := by
  ipra_rw [mul_comm N M] using [subst_matEq,subst_metricGram,subst_identityMat]
  exact isometry (interleave_permutes hm hn)

private theorem row_eq (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] boundedRange p M z)
    (hi : Γ ⊢[PRAAx] lt i (M*N)) (hj : Γ ⊢[PRAAx] lt j (M*N)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (shuffle M N) (matrix (copies p) (M*N) (pairT M z)) (M*N) (M*N) (M*N)) i j)
      (cell (matMul (matrix (permuteBlocks p) (M*N) (pairT N z)) (shuffle M N) (M*N) (M*N) (M*N)) i j) := by
  have left := (interleave_permutes hm hn).andE₁
  have right := blocks_range hn h
  refine rationalEq_trans (mul_at _ left hi hj)
    (rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_symm (mul_at _ right hi hj)))
  exact (matrix_at (copies p) (pairT M z) (range_at _ _ _ _ left hi) hj).eqTrans
    ((cell_congr (.eqRefl _) (interleave_blocks hm hn hi p z).eqSymm (.eqRefl _)).eqTrans
      (matrix_at interleave (pairT M N) (range_at _ _ _ _ right hi) hj).eqSymm)

theorem shuffle_copies (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] boundedRange p M z) :
    let S := shuffle M N
    let A := matrix (copies p) (N*M) (pairT M z)
    let B := matKron (matrix p M z) (identityMat N) M M N N
    Γ ⊢[PRAAx] matEq (matMul S A (M*N) (N*M) (N*M)) (matMul B S (M*N) (M*N) (N*M)) (M*N) (N*M) := by
  dsimp only
  ipra_rw [mul_comm N M] using [subst_matMul,subst_matrix,subst_matEq]
  refine matEq_trans ?_ (matEq_symm (matMul_congr_left (shuffle M N) _ _ _ (kron_blocks hn h)))
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hm,hn,h] using [subst_boundedRange,subst_matMul,subst_matrix,subst_shuffle,
    subst_rationalEq,subst_cell]
  exact row_eq hm hn h hi hj

#print axioms shuffle_gram
#print axioms shuffle_copies

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
