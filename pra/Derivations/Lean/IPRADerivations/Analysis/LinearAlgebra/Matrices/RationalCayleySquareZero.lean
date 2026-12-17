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
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq transpose_identityMat)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left
  matMul_sub_right metricGram transpose_matAdd transpose_matSub)
open RationalBlockTriangular (zeroMat matAdd_assoc matAdd_zero_right matAdd_comm)
open RationalCyclicAction (commutes commute_add commute_difference commute_id flip)
open RationalMatrixTraceAndProjectors (matSub_zero_right matAdd_sub_cancel matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G M N X m k : PTm n}

def lift (M N m : PTm n) :=
  matMul (matAdd (identityMat m) M m m) (matSub (identityMat m) N m m) m m m

def transform (M N m : PTm n) := matMul (side M N m) (lift M N m) m m m

theorem side_apply (M N X m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (side M N m) X m m k)
      (matAdd X (matSub (matMul M X m m k) (matMul N X m m k) m k) m k) m k :=
  matEq_trans (matMul_add_left _ _ X m m k)
    (matAdd_congr_matEq (matMul_id_left X m k) (matMul_sub_left M N X m m k))

theorem side_fixes (left : Γ ⊢[PRAAx] matEq (matMul M X m m k) (zeroMat m k) m k)
    (right : Γ ⊢[PRAAx] matEq (matMul N X m m k) (zeroMat m k) m k) :
    Γ ⊢[PRAAx] matEq (matMul (side M N m) X m m k) X m k :=
  matEq_trans (side_apply M N X m k)
    (matEq_trans (matAdd_congr_matEq (matEq_refl X m k)
      (matEq_trans (matSub_congr_matEq left right) (matSub_self _ m k))) (matAdd_zero_right _ _ _))

theorem opposite_inverse (nil : Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m) :
    let I := identityMat m
    Γ ⊢[PRAAx] matEq (matMul (matAdd I N m m) (matSub I N m m) m m m) I m m := by
  intro I
  let D := matSub I N m m
  have self : Γ ⊢[PRAAx] commutes N N m := matEq_refl _ _ _
  have e := commute_difference (flip (commute_add (commute_id _ _) self))
  have fix := matEq_trans (matMul_sub_left I N N m m m)
    (matEq_trans (matSub_congr_matEq (matMul_id_left N m m) nil) (matSub_zero_right _ _ _))
  exact matEq_trans e (matEq_trans (matMul_add_right D I N m m m)
    (matEq_trans (matAdd_congr_matEq (matMul_id_right D m m) fix) (matAdd_sub_cancel I N m m)))

theorem lift_inverse (mm : Γ ⊢[PRAAx] matEq (matMul M M m m m) (zeroMat m m) m m)
    (nn : Γ ⊢[PRAAx] matEq (matMul N N m m m) (zeroMat m m) m m)
    (nm : Γ ⊢[PRAAx] matEq (matMul N M m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (side N M m) (lift M N m) m m m) (identityMat m) m m := by
  let I := identityMat m
  let D := side N M m
  have add := matEq_trans (matMul_add_right D I M m m m)
    (matAdd_congr_matEq (matMul_id_right D m m) (side_fixes nm mm))
  have cancel := matEq_trans (matAdd_assoc (Γ := Γ) I (matSub N M m m) M m m)
    (matAdd_congr_matEq (matEq_refl I m m) (matAdd_sub_cancel N M m m))
  exact matEq_trans (matEq_symm (matMul_assoc D (matAdd I M m m) (matSub I N m m) m m m m))
    (matEq_trans (matMul_congr_left _ _ _ _ (matEq_trans add cancel)) (opposite_inverse nn))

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
  let I := identityMat m
  let C := side M N m
  let U := matAdd I M m m
  have fixed := matEq_trans (matMul_sub_left I N X m m k)
    (matEq_trans (matSub_congr_matEq (matMul_id_left X m k) nx) (matSub_zero_right _ _ _))
  have step := matEq_trans (matMul_assoc U (matSub I N m m) X m m m k)
    (matEq_trans (matMul_congr_right U m m k fixed) (matEq_trans (matMul_add_left I M X m m k)
      (matAdd_congr_matEq (matMul_id_left X m k) (matEq_refl Y m k))))
  have first := matEq_trans (side_apply M N X m k)
    (matAdd_congr_matEq (matEq_refl X m k)
      (matEq_trans (matSub_congr_matEq (matEq_refl Y m k) nx) (matSub_zero_right _ _ _)))
  have last := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) C M X m m m k))
    (matMul_congr_left X m m k (side_fixes mm nm))
  exact matEq_trans (matMul_assoc C (lift M N m) X m m m k)
    (matEq_trans (matMul_congr_right C m m k step)
      (matEq_trans (matMul_add_right C X Y m m k) (matAdd_congr_matEq first last)))

#print axioms side_apply
#print axioms side_fixes
#print axioms opposite_inverse
#print axioms lift_inverse
#print axioms transform_isometry
#print axioms transform_apply

end LeanProofs.IPRA.Analysis.RationalCayley
