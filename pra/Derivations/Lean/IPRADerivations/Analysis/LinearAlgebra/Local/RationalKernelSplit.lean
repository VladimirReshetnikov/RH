import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail

/-! # The leading square block and the negative of the last row

Write a matrix of height p + 1 and width p as the stack [S, −R].
Both blocks are integral if the original matrix is integral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelTail

open_ipra
open RationalMatrixDistributivity (matNeg_neg)
open RationalBlockMatrices (subMat subst_subMat vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg matEq_vcatMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_neg)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra (matEq matEq_trans matEq_refl matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A p : PTm n}

def S (A p : PTm n) := subMat A zero zero p p

def R (A p : PTm n) := matNeg (subMat A p zero one p) one p

ipra_subst S [subst_subMat]
ipra_subst R [subst_matNeg,subst_subMat]

theorem integer_S (h : Γ ⊢[PRAAx] integerRect A (p+one) p) :
    Γ ⊢[PRAAx] integerMatrix (S A p) p :=
  integer_submatrix (le_congr (zero_add p).eqSymm (.eqRefl _) (le_add_right p one))
    (le_congr (zero_add p).eqSymm (.eqRefl _) (le_refl p)) h

theorem integer_R (h : Γ ⊢[PRAAx] integerRect A (p+one) p) :
    Γ ⊢[PRAAx] integerRect (R A p) one p :=
  integer_neg (integer_submatrix (le_refl (p+one))
    (le_congr (zero_add p).eqSymm (.eqRefl _) (le_refl p)) h)

theorem split_rows (A p : PTm n) :
    Γ ⊢[PRAAx] matEq A (vcatMat (S A p) (matNeg (R A p) one p) p one p) (p+one) p :=
  matEq_trans (matEq_vcat_subMat A p one p)
    (matEq_vcatMat (matEq_refl _ p p) (matEq_symm (matNeg_neg _ one p)))

#print axioms integer_S
#print axioms integer_R
#print axioms split_rows

end LeanProofs.IPRA.Analysis.RationalKernelTail
