import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Recovering the trailing column by evaluation at the algebra unit -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTrailingMinor

open_ipra
open RationalBlockMatrices (subMat vcatMat)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_vcat_left matMul_zero_left)
open RationalLocalDefect (matMul_subMat_rows)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg regRep algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h M Y p δ ε : PTm n}

theorem trailing_column (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (image : Γ ⊢[PRAAx] matEq (matMul M Y (p+h) (p+h) h)
      (vcatMat (zeroMat p h) (regRep E h δ) p h h) (p+h) h)
    (bottom : Γ ⊢[PRAAx] matEq (subMat Y p zero h h) (regRep E h ε) h h) :
    let y := matMul Y a (p+h) h one
    Γ ⊢[PRAAx] matEq (matMul M y (p+h) (p+h) one)
      (vcatMat (zeroMat p one) δ p h one) (p+h) one ⋏ matEq (subMat y p zero h one) ε h one := by
  intro y
  refine .andI ?_ ?_
  · refine matEq_trans (matEq_symm (matMul_assoc M Y a (p+h) (p+h) h one))
      (matEq_trans (matMul_congr_left a (p+h) h one image) ?_)
    exact matEq_trans (matMul_vcat_left _ _ a p h h one)
      (matEq_vcatMat (matMul_zero_left p h one a) (algCoords_regRep E a h δ alg))
  · exact matEq_trans (matEq_symm (matMul_subMat_rows Y a p h (p+h) h one (le_refl _)))
      (matEq_trans (matMul_congr_left a h h one bottom) (algCoords_regRep E a h ε alg))

#print axioms trailing_column

end LeanProofs.IPRA.Analysis.RationalTrailingMinor
