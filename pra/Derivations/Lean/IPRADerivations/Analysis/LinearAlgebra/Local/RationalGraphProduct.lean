import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Determinant of a retraction stacked with graph equations

On the columns [S; Y] the upper rows give the identity and the lower
rows give zero. Completing those columns by the last coordinate vectors
therefore yields an upper triangular product with diagonal blocks I, A. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGraphProduct

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg zeroMat matMul_hcat_vcat
  matAdd_congr_matEq matAdd_comm matAdd_neg_cancel)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_stack integer_hcat integer_neg)
open RationalKernelProduct (kernel_product recover_last)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D S Y X A p q k : PTm n}

def graph (D X A p q : PTm n) :=
  vcatMat D (hcatMat (matNeg X q p) A q p q) p q (p+q)

ipra_subst graph [subst_vcatMat,subst_hcatMat,subst_matNeg]

theorem integer_graph (id : Γ ⊢[PRAAx] integerRect D p (p+q))
    (ix : Γ ⊢[PRAAx] integerRect X q p) (ia : Γ ⊢[PRAAx] integerMatrix A q) :
    Γ ⊢[PRAAx] integerMatrix (graph D X A p q) (p+q) :=
  integer_stack D _ p q id (integer_hcat (integer_neg ix) ia)

theorem annihilate (eq : Γ ⊢[PRAAx] matEq (matMul X S q p k) (matMul A Y q q k) q k) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat (matNeg X q p) A q p q) (vcatMat S Y p q k)
      q (p+q) k) (zeroMat q k) q k := by
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ q p q k) ?_
  exact matEq_trans (matAdd_congr_matEq (matMul_neg_left X S q p k) (matEq_symm eq))
    (matEq_trans (matAdd_comm _ _ q k) (matAdd_neg_cancel _ q k))

theorem factor
    (inv : Γ ⊢[PRAAx] matEq (matMul D (vcatMat S Y p q p) p (p+q) p) (identityMat p) p p)
    (eq : Γ ⊢[PRAAx] matEq (matMul X S q p p) (matMul A Y q q p) q p) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant (graph D X A p q) (p+q)) (determinant S p))
      (determinant A q) :=
  kernel_product D _ S Y A p q inv (annihilate eq) (recover_last _ A p q)

#print axioms integer_graph
#print axioms factor

end LeanProofs.IPRA.Analysis.RationalGraphProduct
