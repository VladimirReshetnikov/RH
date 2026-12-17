import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

/-! # Products of rational matrices with independent columns

Compose the two left inverses in reverse order. Neither factor
needs to be square. Conversely, recovering any injection from the
output of a matrix certifies independence of its columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V m b k : PTm n}

theorem left_inverse_mul
    (ha : Γ ⊢[PRAAx] matEq (matMul U A b m b) (identityMat b) b b)
    (hb : Γ ⊢[PRAAx] matEq (matMul V B k b k) (identityMat k) k k) :
    Γ ⊢[PRAAx] matEq (matMul (matMul V U k b m) (matMul A B m b k) k m k)
      (identityMat k) k k := by
  have cancel := matEq_trans (matEq_symm (matMul_assoc U A B b m b k))
    (matEq_trans (matMul_congr_left B b b k ha) (matMul_id_left B b k))
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right V k b k cancel) hb)

theorem full_columns_mul (ha : Γ ⊢[PRAAx] fullColumns A m b) (hb : Γ ⊢[PRAAx] fullColumns B b k) :
    Γ ⊢[PRAAx] fullColumns (matMul A B m b k) m k :=
  full_of_left_inverse (left_inverse_mul (left_inverse _ _ _ ha) (left_inverse _ _ _ hb))

theorem full_of_recovery {F : PTm n} (hf : Γ ⊢[PRAAx] fullColumns F m k)
    (he : Γ ⊢[PRAAx] matEq F (matMul A B m b k) m k) :
    Γ ⊢[PRAAx] fullColumns B b k := by
  have l := matEq_trans (matMul_congr_right (leftInverse F m k) k m k (matEq_symm he))
    (left_inverse _ _ _ hf)
  exact full_of_left_inverse (matEq_trans (matMul_assoc _ _ _ _ _ _ _) l)

#print axioms full_of_recovery
#print axioms left_inverse_mul
#print axioms full_columns_mul

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
