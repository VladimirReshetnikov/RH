import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowSliceBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Reading matrix entries by evaluating a row on basis columns and their products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalBlockMatrices (subMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at regRep_stdCol algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d U a i j : PTm n}

theorem slice_standard (ha : Γ ⊢[PRAAx] lt a d) (hj : Γ ⊢[PRAAx] lt j d)
    (s : Γ ⊢[PRAAx] matEq (subMat G a zero one d) U one d) :
    Γ ⊢[PRAAx] rationalEq (cell G a j) (dot U d (stdCol d j)) :=
  rationalEq_congr (colOfMat_at G j d a ha) (slice_dot (stdCol d j) ha s)
    (matEq_at (matEq_symm (matMul_stdCol G d d j hj)) ha (le_refl one))

theorem slice_product (E : PTm n) (ha : Γ ⊢[PRAAx] lt a d) (hi : Γ ⊢[PRAAx] lt i d)
    (hj : Γ ⊢[PRAAx] lt j d) (s : Γ ⊢[PRAAx] matEq (subMat G a zero one d) U one d) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul G (entry E i) d d d) a j)
      (dot U d (algMul E d (stdCol d i) (stdCol d j))) := by
  have basis := matMul_congr_left (stdCol d j) d d one (matEq_symm (regRep_stdCol E d i hi))
  have col := matEq_trans (matEq_symm (matMul_stdCol (matMul G (entry E i) d d d) d d j hj))
    (matEq_trans (matMul_assoc G (entry E i) (stdCol d j) d d d one)
      (matMul_congr_right G d d one basis))
  exact rationalEq_congr (colOfMat_at _ j d a ha)
    (slice_dot (algMul E d (stdCol d i) (stdCol d j)) ha s) (matEq_at col ha (le_refl one))

#print axioms slice_standard
#print axioms slice_product

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
