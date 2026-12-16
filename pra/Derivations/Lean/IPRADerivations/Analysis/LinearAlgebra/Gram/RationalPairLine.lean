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
  have read := matEq_trans (matMul_congr_right R h h b row)
    (matEq_trans (matEq_symm (matMul_assoc R S L h h h b))
      (matEq_trans (matMul_congr_left L h h b (ratInv_mul_left S h ns)) (matMul_id_left L h b)))
  have rows := matEq_trans (selected_rows (Γ := Γ) H Z D b h k)
    (matEq_trans (matMul_congr_left _ k h b (transpose_transpose U k h))
      (matEq_trans (matMul_assoc A R _ k h h b) (matMul_congr_right A k h b read)))
  have span := forms_injective nz (matEq_trans wr (matEq_symm rows))
  have coord := matEq_trans (matMul_congr_right L h b k span)
    (matEq_trans (matEq_symm (matMul_assoc L Z D h b h k))
      (matEq_trans (matMul_congr_left D h h k unit) (matMul_id_left D h k)))
  exact matEq_trans span (matMul_congr_right Z b h k (matEq_symm coord))

#print axioms forms_injective
#print axioms pair_line

end LeanProofs.IPRA.Analysis.RationalSelectedTests
