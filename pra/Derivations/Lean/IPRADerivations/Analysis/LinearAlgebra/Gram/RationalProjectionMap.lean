import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedLevel

/-! # Reading projected values on lifts

On any lift whose image W is killed by T, a row correction through
the enlarged constraints vanishes. The remaining value P W is
independent of the lift and follows every change of columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedLevel

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matAdd matMul_zero_right matAdd_congr_matEq matAdd_zero_right)
open RationalLevelColumns (lifts)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D T W X Z R P L a b e m k p j : PTm n}

theorem read (src : Γ ⊢[PRAAx] lifts A B C D W X Z a b m k p)
    (tw : Γ ⊢[PRAAx] matEq (matMul T W e b p) (zeroMat e p) e p)
    (eq : Γ ⊢[PRAAx] matEq R (matAdd (matMul P (hcatMat C D b m k) j b (m+k))
      (matMul L (constraints A B C D T a b e m k) j (a+e) (m+k)) j (m+k)) j (m+k)) :
    Γ ⊢[PRAAx] matEq (matMul R (vcatMat X Z m k p) j (m+k) p) (matMul P W j b p) j p := by
  let V := vcatMat X Z m k p
  have image := matEq_trans (matMul_assoc P (hcatMat C D b m k) V j b (m+k) p)
    (matMul_congr_right P j b p src.andE₂)
  have drop := matEq_trans (matMul_assoc L _ V j (a+e) (m+k) p)
    (matEq_trans (matMul_congr_right L j (a+e) p (vanishing src tw)) (matMul_zero_right j (a+e) p L))
  refine matEq_trans (matMul_congr_left V j (m+k) p eq) ?_
  exact matEq_trans (matMul_add_left _ _ V j (m+k) p)
    (matEq_trans (matAdd_congr_matEq image drop) (matAdd_zero_right _ j p))

theorem transport {V S V' Y Y' q : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matMul V S b p q) V' b q)
    (src : Γ ⊢[PRAAx] matEq Y (matMul P V j b p) j p)
    (dst : Γ ⊢[PRAAx] matEq Y' (matMul P V' j b q) j q) :
    Γ ⊢[PRAAx] matEq (matMul Y S j p q) Y' j q :=
  matEq_trans (matMul_congr_left S j p q src) (matEq_trans (matMul_assoc P V S j b p q)
    (matEq_trans (matMul_congr_right P j b q eq) (matEq_symm dst)))

#print axioms read
#print axioms transport

end LeanProofs.IPRA.Analysis.RationalProjectedLevel
