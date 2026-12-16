import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Extending a matrix congruence by one row

When the next row requires a further change of columns T, the old
quotient matrix R changes to R T before appending the new quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (matEq_vcatMat matMul_vcat_left)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul integer_vcat)
open RationalLocalInversion (scaleMat scaleMat_eq_mul_right scaleMat_mul_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W w S T R B M q p : PTm n}

def stack (R T B q p : PTm n) := vcatMat (matMul R T q p p) B q one p

ipra_subst stack [subst_vcatMat,subst_matMul]

theorem integer_stack (ir : Γ ⊢[PRAAx] integerRect R q p) (it : Γ ⊢[PRAAx] integerMatrix T p)
    (ib : Γ ⊢[PRAAx] integerRect B one p) :
    Γ ⊢[PRAAx] integerRect (stack R T B q p) (q+one) p :=
  integer_vcat (integer_mul ir it) ib

theorem scale_vcat (s A B q r p : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (vcatMat A B q r p) (q+r) p)
      (vcatMat (scaleMat s A q p) (scaleMat s B r p) q r p) (q+r) p :=
  matEq_trans (scaleMat_eq_mul_right s _ (q+r) p)
    (matEq_trans (matMul_vcat_left A B _ q r p p)
      (matEq_symm (matEq_vcatMat (scaleMat_eq_mul_right s A q p) (scaleMat_eq_mul_right s B r p))))

theorem stack_eq (old : Γ ⊢[PRAAx] matEq (matMul W S q p p) (scaleMat (natCode M) R q p) q p)
    (next : Γ ⊢[PRAAx] matEq (matMul (matMul w S one p p) T one p p)
      (scaleMat (natCode M) B one p) one p) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat W w q one p) (matMul S T p p p) (q+one) p p)
      (scaleMat (natCode M) (stack R T B q p) (q+one) p) (q+one) p := by
  have top := matEq_trans (matEq_symm (matMul_assoc W S T q p p p))
    (matEq_trans (matMul_congr_left T q p p old) (scaleMat_mul_right _ R T q p p))
  have bot := matEq_trans (matEq_symm (matMul_assoc w S T one p p p)) next
  exact matEq_trans (matMul_vcat_left W w _ q one p p)
    (matEq_trans (matEq_vcatMat top bot) (matEq_symm (scale_vcat _ _ B q one p)))

#print axioms integer_stack
#print axioms stack_eq

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
