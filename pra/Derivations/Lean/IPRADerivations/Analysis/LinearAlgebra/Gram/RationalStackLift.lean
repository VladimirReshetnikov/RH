import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderShift

/-! # Two coordinates on a constrained lift

The second coordinate can be evaluated on the target of a lift
when the constraints vanish. Retain the error map on arbitrary
columns for use before either lattice basis change. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat matMul_vcat_left
  matAdd_zero_right matEq_vcatMat matAdd_congr_matEq matMul_zero_left)
open RationalBorderMetric (add_vcat)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A F S T K R h b e m r G : PTm n}

def readRows (A S T h b m : PTm n) :=
  vcatMat (matMul A S h b m) (matMul A T h b m) h h m

def readError (A K h b r : PTm n) :=
  vcatMat (zeroMat h r) (matMul A K h b r) h h r

theorem stack_lift (forms : Γ ⊢[PRAAx] matEq G (stackRows A F h b) e b)
    (dim : Γ ⊢[PRAAx] e ≐ h+h)
    (graph : Γ ⊢[PRAAx] matEq (matMul F S b b m) (matAdd T (matMul K R b r m) b m) b m) :
    Γ ⊢[PRAAx] matEq (matMul G S e b m)
      (matAdd (readRows A S T h b m) (matMul (readError A K h b r) R e r m) e m) e m := by
  ipra_rw [dim] at forms using [subst_matEq]
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_matAdd]
  have lower := matEq_trans (matMul_assoc A F S h b b m)
    (matEq_trans (matMul_congr_right A h b m graph)
      (matEq_trans (matMul_add_right A T _ h b m)
        (matAdd_congr_matEq (matEq_refl _ h m) (matEq_symm (matMul_assoc A K R h b r m)))))
  have left := matEq_trans (matMul_congr_left S (h+h) b m forms)
    (matEq_trans (matMul_vcat_left _ _ _ h h b m) (matEq_vcatMat (matEq_refl _ h m) lower))
  have err := matEq_trans (matMul_vcat_left (Γ := Γ) (zeroMat h r) (matMul A K h b r) R h h r m)
    (matEq_vcatMat (matMul_zero_left _ _ _ _) (matEq_refl _ h m))
  refine matEq_trans left (matEq_symm ?_)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ (h+h) m) err) ?_
  exact matEq_trans (add_vcat _ _ _ _ h h m)
    (matEq_vcatMat (matAdd_zero_right _ h m) (matEq_refl _ h m))

#print axioms stack_lift

end LeanProofs.IPRA.Analysis.RationalSelectedTests
