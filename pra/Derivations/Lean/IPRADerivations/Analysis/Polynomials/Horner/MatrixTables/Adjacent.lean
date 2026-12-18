import IPRADerivations.Analysis.Polynomials.Horner.MatrixTables.Program
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedDifference

/-!
# The adjacent-difference identity for one Horner step

Write A,B,C for the first node and the two end nodes. Two adjacent
identities R(A−B)=X−Y and S(A−C)=R−T imply
(R+SC)(A−C)=(X+RB)−(Y+TC).
Only A and C need to commute.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalCyclicAction (commutes)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixAverages (sub_of_sum)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C X Y R S T m : PTm n}

private theorem swap_tail (A B C m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B m m) C m m) (matAdd (matAdd A C m m) B m m) m m :=
  matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_comm _ _ _ _)) (matEq_symm (matAdd_assoc _ _ _ _ _)))

private theorem rectangle (C : PTm n) (e : Γ ⊢[PRAAx] matEq (matSub A B m m) (matSub X Y m m) m m) :
    Γ ⊢[PRAAx] matEq (matSub A C m m)
      (matSub (matAdd X B m m) (matAdd Y C m m) m m) m m := by
  refine sub_of_sum (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_comm _ _ _ _))
    (matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _)) ?_))
  have a := matEq_trans (matAdd_congr_matEq e (matEq_refl Y m m)) (matAdd_sub_cancel _ _ _ _)
  refine matEq_trans (matAdd_congr_matEq (matAdd_sub_cancel _ _ _ _) (matEq_refl _ _ _)) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_symm (matAdd_sub_cancel A B m m)) (matEq_refl _ _ _))
    (matEq_trans (swap_tail _ _ _ _) (matAdd_congr_matEq a (matEq_refl _ _ _)))

private theorem telescope (A B C m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matSub A B m m) (matSub B C m m) m m) (matSub A C m m) m m :=
  sub_of_sum (matEq_trans (matAdd_assoc _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_sub_cancel _ _ _ _))
      (matAdd_sub_cancel _ _ _ _)))

private theorem cross (h : Γ ⊢[PRAAx] commutes A C m)
    (b : Γ ⊢[PRAAx] matEq (matMul S (matSub A C m m) m m m) (matSub R T m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul S C m m m) (matSub A C m m) m m m)
      (matSub (matMul R C m m m) (matMul T C m m m) m m) m m := by
  have c : Γ ⊢[PRAAx] commutes C (matSub A C m m) m :=
    matEq_trans (matMul_sub_right _ _ _ _ _ _)
      (matEq_trans (matSub_congr_matEq (matEq_symm h) (matEq_refl _ _ _))
        (matEq_symm (matMul_sub_left _ _ _ _ _ _)))
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matMul_congr_right _ _ _ _ c) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matEq_trans (matMul_congr_left _ _ _ _ b) (matMul_sub_left _ _ _ _ _ _))

theorem update_difference (h : Γ ⊢[PRAAx] commutes A C m)
    (a : Γ ⊢[PRAAx] matEq (matMul R (matSub A B m m) m m m) (matSub X Y m m) m m)
    (b : Γ ⊢[PRAAx] matEq (matMul S (matSub A C m m) m m m) (matSub R T m m) m m) :
    Γ ⊢[PRAAx] matEq
      (matMul (matAdd R (matMul S C m m m) m m) (matSub A C m m) m m m)
      (matSub (matAdd X (matMul R B m m m) m m) (matAdd Y (matMul T C m m m) m m) m m) m m :=
  matEq_trans (matMul_add_left _ _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matMul_sub_right _ _ _ _ _ _) (cross h b))
      (matEq_trans (telescope _ _ _ _) (rectangle _ (matEq_trans (matEq_symm
        (matMul_sub_right _ _ _ _ _ _)) a))))

#print axioms update_difference

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
