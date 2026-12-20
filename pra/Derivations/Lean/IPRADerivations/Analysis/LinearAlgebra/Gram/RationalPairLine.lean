import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing

/-! # Recovering columns from a common row space

For a nonsingular form H, factoring WᵀH through ZᵀH makes W a
combination of the columns of Z. Any left inverse of Z then reads
the coefficients, even for a nonsymmetric form. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_transpose)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H Z W X L A S b h k : PTm n}

theorem forms_injective (nz : Γ ⊢[PRAAx] nonzero (determinant H b))
    (eq : Γ ⊢[PRAAx] matEq (forms H W b k) (forms H X b k) k b) :
    Γ ⊢[PRAAx] matEq W X b k := by
  have undo (Y : PTm n) : Γ ⊢[PRAAx] matEq (matMul (forms H Y b k) (ratInv H b) k b b)
      (transpose Y b k) k b :=
    matEq_trans (matMul_assoc _ H _ k b b b)
      (matEq_trans (matMul_congr_right _ k b b (ratInv_mul_right H b nz)) (matMul_id_right _ k b))
  have tr := matEq_trans (matEq_symm (undo W))
    (matEq_trans (matMul_congr_left _ k b b eq) (undo X))
  exact matEq_trans (matEq_symm (transpose_transpose W b k))
    (matEq_trans (transpose_congr_matEq tr) (transpose_transpose X b k))

theorem pair_line (nz : Γ ⊢[PRAAx] nonzero (determinant H b))
    (row : Γ ⊢[PRAAx] matEq (forms H Z b h) (matMul S L h h b) h b)
    (ns : Γ ⊢[PRAAx] nonzero (determinant S h))
    (unit : Γ ⊢[PRAAx] matEq (matMul L Z h b h) (identityMat h) h h)
    (wr : Γ ⊢[PRAAx] matEq (forms H W b k) (matMul A L k h b) k b) :
    Γ ⊢[PRAAx] matEq W (matMul Z (matMul L W h b k) b h k) b k := by
  let R := ratInv S h
  let U := matMul A R k h h
  let D := transpose U k h
  have tr : Γ ⊢[PRAAx] matEq (transpose D h k) (matMul A (ratInv S h) k h h) k h :=
    transpose_transpose U k h
  have span : Γ ⊢[PRAAx] matEq W (matMul Z D b h k) b k := by
    refine forms_injective nz ?_
    dsimp only [forms] at row wr ⊢
    ipra_mat_mul [wr, selected_rows (Γ := Γ) H Z D b h k, tr, row, ratInv_mul_left S h ns]
  ipra_mat_mul [span, unit]

#print axioms forms_injective
#print axioms pair_line

end LeanProofs.IPRA.Analysis.RationalSelectedTests
