import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Gram determinant from a decomposition modulo an orthogonal block

If Z = B T + Y K and Zᵀ H Y = 0, then the Gram matrix of Z is
(Zᵀ H B) T. Neither block has to be independent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalJacobiProduct

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat matAdd matMul_zero_left matAdd_congr_matEq matAdd_zero_right)
open RationalDivision (rationalEq_trans)
open RationalGramFactors (disc)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project (A B Y Z T K a b p q r : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul A Y a b q) (zeroMat a q) a q)
    (eq : Γ ⊢[PRAAx] matEq Z (matAdd (matMul B T b r p) (matMul Y K b q p) b p) b p) :
    Γ ⊢[PRAAx] matEq (matMul A Z a b p) (matMul (matMul A B a b r) T a r p) a p := by
  have drop := matEq_trans (matEq_symm (matMul_assoc A Y K a b q p))
    (matEq_trans (matMul_congr_left K a q p orth) (matMul_zero_left a q p K))
  refine matEq_trans (matMul_congr_right A a b p eq) (matEq_trans (matMul_add_right _ _ _ a b p) ?_)
  exact matEq_trans (matAdd_congr_matEq (matEq_symm (matMul_assoc A B T a b r p)) drop)
    (matAdd_zero_right _ a p)

theorem factor (H B Y Z T K b p q : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Z b p) H p b b) Y p b q)
      (zeroMat p q) p q)
    (eq : Γ ⊢[PRAAx] matEq Z (matAdd (matMul B T b p p) (matMul Y K b q p) b p) b p) :
    Γ ⊢[PRAAx] rationalEq (disc H Z b p)
      (multiply (determinant (pairing H Z B b p) p) (determinant T p)) :=
  rationalEq_trans (determinant_congr_matEq _ _ p (project _ B Y Z T K p b p q p orth eq))
    (determinant_matMul (pairing H Z B b p) T p)

#print axioms factor

end LeanProofs.IPRA.Analysis.RationalJacobiProduct
