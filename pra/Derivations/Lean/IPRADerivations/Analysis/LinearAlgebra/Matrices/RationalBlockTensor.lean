import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInterleave

/-! # Tensor a row selection with an identity

The selected row determines the new block and the offset within the
block stays fixed. A range bound suffices, even for repeated rows. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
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

theorem kron_block_at (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] boundedRange p M z)
    (hi : Γ ⊢[PRAAx] lt i (M*N)) (hj : Γ ⊢[PRAAx] lt j (M*N)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matKron (matrix p M z) (identityMat N) M M N N) i j)
      (cell (matrix (permuteBlocks p) (M*N) (pairT N z)) i j) := by
  let a := inst2 p (quo i N) z
  let t := a*N + rem i N
  have pos := Common.pos_of_one_le hn
  have low := (div_mod_at (x := i) pos).andE₂
  have high := range_at p M z (quo i N) h (kron_quo_lt hi)
  have ht := Order.mul_add_lt_mul high low
  have qr := BlockSum.qr_block (i := a) pos low
  have id := matEq_at (matKron_id M N) ht hj
  have e := (matrix_at (permuteBlocks p) (pairT N z) hi hj).eqTrans
    (cell_congr (.eqRefl _) (permuteBlocks_at p N i z) (.eqRefl j))
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_trans id (rationalEq_of_eq e.eqSymm))
  refine (matKron_at (matrix p M z) (identityMat N) M M N N i j hi hj).eqTrans ?_
  refine Prf.eqTrans ?_ (matKron_at (identityMat M) (identityMat N) M M N N t j ht hj).eqSymm
  exact RationalAlgebra.multiply_congr
    ((matrix_at p z (kron_quo_lt hi) (kron_quo_lt hj)).eqTrans
      (cell_congr (.eqRefl _) qr.andE₁.eqSymm (.eqRefl _)))
    (cell_congr (.eqRefl _) qr.andE₂.eqSymm (.eqRefl _))

theorem kron_blocks (hn : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] boundedRange p M z) :
    Γ ⊢[PRAAx] matEq (matKron (matrix p M z) (identityMat N) M M N N)
      (matrix (permuteBlocks p) (M*N) (pairT N z)) (M*N) (M*N) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hn,h] using [subst_boundedRange,subst_rationalEq,subst_cell,
    subst_matrix,subst_matKron,subst_identityMat]
  exact kron_block_at hn h hi hj

#print axioms kron_blocks

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
