import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestAgreement

/-! # The correction to the second row block under a change of action -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matNeg subst_matNeg matAdd subst_matAdd
  matAdd_congr_matEq matAdd_assoc matAdd_neg_cancel matEq_vcatMat matMul_vcat_left matMul_zero_left)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y A U V h b e : PTm n}

def stackRows (A U h b : PTm n) := vcatMat A (matMul A U h b b) h h b
def correctionRows (A h b : PTm n) := vcatMat (zeroMat h b) (matNeg A h b) h h b

ipra_subst stackRows [subst_vcatMat,subst_matMul]
ipra_subst correctionRows [subst_vcatMat,subst_zeroMat,subst_matNeg]

theorem reverse_difference (U V m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub V U m k) (matNeg (matSub U V m k) m k) m k := by
  refine matEq_eq_matNeg_of_matAdd_zero ?_
  exact matEq_trans (matEq_symm (matAdd_assoc (matSub V U m k) U (matNeg V m k) m k))
    (matEq_trans (matAdd_congr_matEq (matAdd_sub_cancel V U m k) (matEq_refl _ m k))
      (matAdd_neg_cancel V m k))

theorem stack_difference (eqX : Γ ⊢[PRAAx] matEq X (stackRows A U h b) e b)
    (eqY : Γ ⊢[PRAAx] matEq Y (stackRows A V h b) e b)
    (dim : Γ ⊢[PRAAx] e ≐ h+h) :
    Γ ⊢[PRAAx] matEq Y (matAdd X (matMul (correctionRows A h b) (matSub U V b b) e b b) e b) e b := by
  refine matEq_trans eqY (matEq_trans ?_ (matAdd_congr_matEq (matEq_symm eqX) (matEq_refl _ e b)))
  ipra_rw [dim] using [subst_matEq,subst_matAdd,subst_matMul,subst_correctionRows,subst_stackRows,subst_matSub]
  have flip := matEq_trans (matMul_congr_right A h b b (reverse_difference (Γ := Γ) U V b b))
    (matEq_trans (matMul_neg_right A _ h b b) (matEq_symm (matMul_neg_left A _ h b b)))
  refine matEq_trans (stacked A A V U h h b b) (matAdd_congr_matEq (matEq_refl _ _ _) ?_)
  refine matEq_trans (matMul_vcat_left _ _ _ h h b b) ?_
  refine matEq_trans (matEq_vcatMat ?_ flip) (matEq_symm (matMul_vcat_left _ _ _ h h b b))
  exact matEq_trans (matMul_zero_left h b b _) (matEq_symm (matMul_zero_left h b b _))

#print axioms stack_difference

end LeanProofs.IPRA.Analysis.RationalSelectedTests
