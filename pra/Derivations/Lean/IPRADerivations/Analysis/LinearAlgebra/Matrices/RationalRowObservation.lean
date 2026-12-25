import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Testing a rational row against a fixed column -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalRowObservation

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq)
open RationalArithmetic (add)
open RationalBlockTriangular (zeroMat zeroMat_at matAdd matAdd_at matMul_zero_left)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (matMul subst_matMul matEq matEq_at matMul_congr_left matEq_trans)
open RationalMatrixDistributivity (matMul_add_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z d h j : PTm n}

def read (X K d h j : PTm n) := cell (matMul X K one d h) zero j

ipra_subst read [subst_cell,subst_matMul]

theorem read_zero (K : PTm n) (hj : Γ ⊢[PRAAx] lt j h)
    (z : Γ ⊢[PRAAx] matEq X (zeroMat one d) one d) :
    Γ ⊢[PRAAx] rationalEq (read X K d h j) scalarZero := by
  have eq := matEq_trans (matMul_congr_left K one d h z) (matMul_zero_left _ _ _ _)
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_trans (matEq_at eq hi hj) (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj))

theorem read_add (K : PTm n) (hj : Γ ⊢[PRAAx] lt j h)
    (s : Γ ⊢[PRAAx] matEq Z (matAdd X Y one d) one d) :
    Γ ⊢[PRAAx] rationalEq (read Z K d h j) (add (read X K d h j) (read Y K d h j)) := by
  have eq := matEq_trans (matMul_congr_left K one d h s) (matMul_add_left _ _ _ _ _ _)
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_trans (matEq_at eq hi hj) (rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hj))

#print axioms subst_read
#print axioms read_zero
#print axioms read_add

end LeanProofs.IPRA.Analysis.RationalRowObservation
