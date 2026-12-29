import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameRetractions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic

/-! # An integral correction to exact intertwining

Suppose both composites of P and R are the same scalar matrix.
The two corrected operators then intertwine in both directions.
The construction uses only sums and products, including when the
common scalar is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 19600

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s P R F G X Y m : PTm n}

def correctSource (P R F G X Y m : PTm n) :=
  matAdd (matMul (matMul X F m m m) P m m m) (matMul (matMul R Y m m m) G m m m) m m

def correctTarget (P R F G X Y m : PTm n) :=
  matAdd (matMul (matMul P X m m m) F m m m) (matMul (matMul Y G m m m) R m m m) m m

ipra_subst [correctSource,correctTarget] [subst_matAdd,subst_matMul]

theorem corrected_intertwine (F G X Y : PTm n)
    (pr : Γ ⊢[PRAAx] matEq (matMul P R m m m) (scaleMat s (identityMat m) m m) m m)
    (rp : Γ ⊢[PRAAx] matEq (matMul R P m m m) (scaleMat s (identityMat m) m m) m m) :
    let X' := correctSource P R F G X Y m
    let Y' := correctTarget P R F G X Y m
    Γ ⊢[PRAAx] matEq (matMul P X' m m m) (matMul Y' P m m m) m m ⋏
      matEq (matMul X' R m m m) (matMul R Y' m m m) m m := by
  dsimp only [correctSource,correctTarget]
  refine .andI ?_ ?_ <;> ipra_mat_expr [pr,rp]

theorem corrected_integral (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (iF : Γ ⊢[PRAAx] integralRect p F m m) (iG : Γ ⊢[PRAAx] integralRect p G m m)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) (iy : Γ ⊢[PRAAx] integralRect p Y m m) :
    Γ ⊢[PRAAx] integralRect p (correctSource P R F G X Y m) m m ⋏
      integralRect p (correctTarget P R F G X Y m) m m := by
  unfold correctSource correctTarget
  refine .andI ?_ ?_ <;> ipra_mat_integral

#print axioms corrected_intertwine
#print axioms corrected_integral

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
