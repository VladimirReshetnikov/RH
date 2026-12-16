import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing

/-! # Vanishing of a matrix with two zero block rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matEq_vcatMat)
open RationalBorderPairing (vcat_zero)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A h b : PTm n}

theorem two_rows_zero
    (top : Γ ⊢[PRAAx] matEq (subMat A (zero*h) zero h b) (zeroMat h b) h b)
    (bot : Γ ⊢[PRAAx] matEq (subMat A (one*h) zero h b) (zeroMat h b) h b) :
    Γ ⊢[PRAAx] matEq A (zeroMat (two*h) b) (two*h) b := by
  have width : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [zero_mul h] at top using [subst_matEq,subst_subMat]
  ipra_rw [one_mul h] at bot using [subst_matEq,subst_subMat]
  ipra_rw [width] using [subst_matEq,subst_zeroMat]
  exact matEq_trans (matEq_vcat_subMat A h h b)
    (matEq_trans (matEq_vcatMat top bot) (vcat_zero h h b))

#print axioms two_rows_zero

end LeanProofs.IPRA.Analysis.RationalBlockRank
