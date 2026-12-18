import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # The centralizer of a matrix is closed under inversion -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {W X Y m : PTm n}

theorem commute_inverse (a : Γ ⊢[PRAAx] commutes W X m)
    (e : Γ ⊢[PRAAx] matEq (matMul X Y m m m) (identityMat m) m m)
    (f : Γ ⊢[PRAAx] matEq (matMul Y X m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] commutes W Y m := by
  have h : Γ ⊢[PRAAx] matEq (matMul X (matMul W Y m m m) m m m) W m m :=
    matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm a))
        (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ e)
          (matMul_id_right _ _ _))))
  exact matEq_trans (matEq_symm (matMul_id_left _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm f))
      (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ h)))

#print axioms commute_inverse

end LeanProofs.IPRA.Analysis.RationalCyclicAction
