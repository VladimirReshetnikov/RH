import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayley

/-! # Cayley transforms from a square-zero map with isotropic image

For M² = N² = NM = 0, the right inverse of I + (N − M) factors
as (I + M)(I − N). On columns killed by N the resulting isometry
adds twice the image under M. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M N X m k : PTm n}

def lift (M N m : PTm n) :=
  matMul (matAdd (identityMat m) M m m) (matSub (identityMat m) N m m) m m m

def transform (M N m : PTm n) := matMul (side M N m) (lift M N m) m m m

theorem side_apply (M N X m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (side M N m) X m m k)
      (matAdd X (matSub (matMul M X m m k) (matMul N X m m k) m k) m k) m k := by
  unfold side
  ipra_mat_expr

theorem side_fixes (left : Γ ⊢[PRAAx] matEq (matMul M X m m k) (zeroMat m k) m k)
    (right : Γ ⊢[PRAAx] matEq (matMul N X m m k) (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul (side M N m) X m m k) X m k := by
  unfold side
  ipra_mat_expr [left, right]

theorem opposite_inverse (nil : Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m) :
    let I := identityMat m
    Γ ⊢[PRAAx] matEq (matMul (matAdd I N m m) (matSub I N m m) m m m) I m m := by
  intro I
  dsimp only [I]
  ipra_mat_expr [nil]

theorem lift_inverse (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (nn : Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m)
    (nm : Γ ⊢[PRAAx] matEq (matMul N M m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (side N M m) (lift M N m) m m m) (identityMat m) m m := by
  unfold side lift
  ipra_mat_expr [mm, nn, nm]

theorem transform_isometry (f : Γ ⊢[PRAAx] adjoints G M N m)
    (g : Γ ⊢[PRAAx] adjoints G N M m)
    (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (nn : Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m)
    (nm : Γ ⊢[PRAAx] matEq (matMul N M m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram G (transform M N m) m m) G m m :=
  isometry f g (lift_inverse mm nn nm)

theorem transform_apply (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (nm : Γ ⊢[PRAAx] matEq (matMul N M m m m) (zeroMat m m) m m)
    (nx : Γ ⊢[PRAAx] matEq (matMul N X m m k) (zeroMat m k) m k) :
    let Y := matMul M X m m k
    Γ ⊢[PRAAx] matEq (matMul (transform M N m) X m m k) (matAdd (matAdd X Y m k) Y m k) m k := by
  intro Y
  dsimp only [Y, transform, lift, side]
  ipra_mat_expr [mm, nm, nx]

#print axioms side_apply
#print axioms side_fixes
#print axioms opposite_inverse
#print axioms lift_inverse
#print axioms transform_isometry
#print axioms transform_apply

end LeanProofs.IPRA.Analysis.RationalCayley
