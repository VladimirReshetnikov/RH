import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledTrailing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingProduct

/-! # Coupling two invertible matrices along their final blocks

The determinant consists of the two uncoupled determinants
and a correction on the last h coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockMatrices (subMat vcatMat subst_subMat)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_zero_right)
open RationalDivision (rationalEq_refl rationalEq_trans rationalEq_multiply_congr)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M P b p h D U V : PTm n}

def corner (D p h : PTm n) := tailCols (vcatMat (zeroMat p h) D p h h) p h

def correction (M D p h : PTm n) :=
  matMul (ratInv M (p+h)) (vcatMat (zeroMat p h) D p h h) (p+h) (p+h) h

theorem solve_corner (D : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant M (p+h))) :
    Γ ⊢[PRAAx] matEq (matMul M (tailCols (correction M D p h) p h) (p+h) (p+h) (p+h))
      (corner D p h) (p+h) (p+h) := by
  let X := vcatMat (zeroMat p h) D p h h
  refine matEq_trans (matMul_hcat_right _ _ _ (p+h) (p+h) p h) ?_
  refine matEq_hcatMat (matMul_zero_right _ _ _ _) ?_
  exact matEq_trans (matEq_symm (matMul_assoc M (ratInv M (p+h)) X (p+h) (p+h) (p+h) h))
    (matEq_trans (matMul_congr_left X (p+h) (p+h) h (ratInv_mul_right _ _ nz))
      (matMul_id_left X (p+h) h))

theorem corner_det (dim : Γ ⊢[PRAAx] b ≐ p+h)
    (nm : Γ ⊢[PRAAx] nonzero (determinant M b))
    (np : Γ ⊢[PRAAx] nonzero (determinant P b))
    (u : Γ ⊢[PRAAx] matEq (matMul (subMat (ratInv M b) p p h h) D h h h) U h h)
    (v : Γ ⊢[PRAAx] matEq (matMul (subMat (ratInv P b) p p h h) D h h h) V h h) :
    let X := corner D p h
    Γ ⊢[PRAAx] rationalEq (determinant (coupled M X X P b) (b+b))
      (multiply (multiply (determinant M b) (determinant P b))
        (determinant (matSub (identityMat h) (matMul V U h h h) h h) h)) := by
  intro X
  ipra_rw [dim] at nm using [subst_nonzero,subst_determinant]
  ipra_rw [dim] at np using [subst_nonzero,subst_determinant]
  ipra_rw [dim] at u using [subst_matEq,subst_matMul,subst_subMat,subst_ratInv]
  ipra_rw [dim] at v using [subst_matEq,subst_matMul,subst_subMat,subst_ratInv]
  ipra_rw [dim] using [subst_rationalEq,subst_determinant,subst_coupled,subst_multiply]
  have left := matEq_trans (trailing_product _ D p h h) u
  have right := matEq_trans (trailing_product _ D p h h) v
  exact rationalEq_trans (coupled_det (solve_corner D nm) (solve_corner D np))
    (rationalEq_multiply_congr (rationalEq_refl _) (coupled_trailing left right))

#print axioms corner_det

end LeanProofs.IPRA.Analysis.RationalCoupled
