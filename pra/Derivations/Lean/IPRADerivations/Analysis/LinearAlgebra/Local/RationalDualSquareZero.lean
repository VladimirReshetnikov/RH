import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReadArrows

/-! # Dual shears of a square-zero matrix

The negative transpose records the infinitesimal action on the dual.
For square-zero matrices the two linear terms cancel and the product
term vanishes, giving an exact inverse transpose for either sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matNeg subst_matNeg integralRect_matNeg zeroMat)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTranspose (integralRect_transpose transpose_congr_matEq)
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Y b : PTm n}

def dualMove (Y b : PTm n) := matNeg (transpose Y b b) b b

ipra_subst dualMove [subst_matNeg,subst_transpose]

theorem dualMove_integral (hp : Γ ⊢[PRAAx] prime p) (iy : Γ ⊢[PRAAx] integralRect p Y b b) :
    Γ ⊢[PRAAx] integralRect p (dualMove Y b) b b :=
  integralRect_matNeg _ _ _ _ hp (integralRect_transpose _ _ _ _ iy)

theorem dualMove_involutive (Y b : PTm n) :
    Γ ⊢[PRAAx] matEq (dualMove (dualMove Y b) b) Y b b := by
  unfold dualMove
  ipra_mat_expr

theorem dualMove_square_zero (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (dualMove Y b) (dualMove Y b) b b b) (zeroMat b b) b b := by
  unfold dualMove
  ipra_mat_expr [transpose_congr_matEq sq]

theorem dualMove_scaled_shears (t : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    let M := scaleMat t Y b b
    let N := scaleMat t (dualMove Y b) b b
    Γ ⊢[PRAAx] matEq (matMul (transpose (complement M b) b b) (complement N b) b b b)
      (identityMat b) b b ⋏
      matEq (matMul (transpose (shear M b) b b) (shear N b) b b b) (identityMat b) b b := by
  dsimp only [dualMove,complement,shear]
  refine .andI ?_ ?_ <;> ipra_mat_expr [transpose_congr_matEq sq]

theorem dualMove_patched_shears (p a ℓ : PTm n)
    (sq : Γ ⊢[PRAAx] matEq (matMul Y Y b b b) (zeroMat b b) b b) :
    let M := undoPower p a (scaleMat (natCode ℓ) Y b b) b
    let N := undoPower p a (scaleMat (natCode ℓ) (dualMove Y b) b b) b
    Γ ⊢[PRAAx] matEq (matMul (transpose (complement M b) b b) (complement N b) b b b)
      (identityMat b) b b ⋏
      matEq (matMul (transpose (shear M b) b b) (shear N b) b b b) (identityMat b) b b := by
  dsimp only [undoPower,dualMove,complement,shear]
  refine .andI ?_ ?_ <;> ipra_mat_expr [transpose_congr_matEq sq]

#print axioms dualMove_integral
#print axioms dualMove_involutive
#print axioms dualMove_square_zero
#print axioms dualMove_scaled_shears
#print axioms dualMove_patched_shears

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
