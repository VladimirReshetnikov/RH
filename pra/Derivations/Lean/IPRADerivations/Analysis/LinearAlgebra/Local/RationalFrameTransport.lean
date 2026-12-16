import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Transport of an image condition under a congruent change of frame

Subtracting M U Z from E X gives a vector Y in the kernel of F.
Since F′ T = F and I = T + M R, the images of Y and M R Y under F′
coincide. Thus U Z + R Y supplies coordinates for the transported condition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFrameTransport

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (zeroMat matAdd matAdd_comm matAdd_congr_matEq matAdd_zero_left)
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_add integer_neg)
open RationalLocalExceptional (matMul_add_left matMul_add_right scaleMat_add)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq
  matSub_self matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E X U Z R Y F F' T G H P d a m p b M : PTm n}

def lift (E X U Z d a m p M : PTm n) :=
  matSub (matMul E X d a p) (scaleMat (natCode M) (matMul U Z d m p) d p) d p

ipra_subst lift [subst_matSub,subst_matMul,subst_scaleMat,subst_natCode]

theorem integer_coordinates (iu : Γ ⊢[PRAAx] integerRect U d m)
    (iz : Γ ⊢[PRAAx] integerRect Z m p) (ir : Γ ⊢[PRAAx] integerRect R d d)
    (iy : Γ ⊢[PRAAx] integerRect Y d p) :
    Γ ⊢[PRAAx] integerRect (matAdd (matMul U Z d m p) (matMul R Y d d p) d p) d p :=
  integer_add (integer_mul iu iz) (integer_mul ir iy)

theorem kernel (fe : Γ ⊢[PRAAx] matEq (matMul F E b d a) G b a)
    (fu : Γ ⊢[PRAAx] matEq (matMul F U b d m) P b m)
    (eq : Γ ⊢[PRAAx] matEq (matMul G X b a p)
      (scaleMat (natCode M) (matMul P Z b m p) b p) b p) :
    Γ ⊢[PRAAx] matEq (matMul F (lift E X U Z d a m p M) b d p) (zeroMat b p) b p := by
  have left := matEq_trans (matEq_symm (matMul_assoc F E X b d a p))
    (matEq_trans (matMul_congr_left X b a p fe) eq)
  have right := matEq_trans (matEq_symm (matMul_assoc F U Z b d m p))
    (matMul_congr_left Z b m p fu)
  exact matEq_trans (matMul_sub_right F _ _ b d p)
    (matEq_trans (matSub_congr_matEq left (matEq_trans (scaleMat_mul_left _ F _ b d p)
      (scaleMat_congr_matEq (rationalEq_refl _) right))) (matSub_self _ b p))

theorem on_kernel (ft : Γ ⊢[PRAAx] matEq (matMul F' T b d d) F b d)
    (id : Γ ⊢[PRAAx] matEq (identityMat d) (matAdd T (scaleMat (natCode M) R d d) d d) d d)
    (fy : Γ ⊢[PRAAx] matEq (matMul F Y b d p) (zeroMat b p) b p) :
    Γ ⊢[PRAAx] matEq (matMul F' Y b d p)
      (matMul F' (scaleMat (natCode M) (matMul R Y d d p) d p) b d p) b p := by
  have split := matEq_trans (matEq_symm (matMul_id_left Y d p))
    (matEq_trans (matMul_congr_left Y d d p id) (matMul_add_left _ _ Y d d p))
  have vanish := matEq_trans (matEq_symm (matMul_assoc F' T Y b d d p))
    (matEq_trans (matMul_congr_left Y b d p ft) fy)
  refine matEq_trans (matMul_congr_right F' b d p split)
    (matEq_trans (matMul_add_right _ _ _ b d p) ?_)
  exact matEq_trans (matAdd_congr_matEq vanish
    (matMul_congr_right F' b d p (scaleMat_mul_right _ R Y d d p))) (matAdd_zero_left _ b p)

theorem image (ie : Γ ⊢[PRAAx] integerRect E d a) (iu : Γ ⊢[PRAAx] integerRect U d m)
    (ix : Γ ⊢[PRAAx] integerRect X a p) (iz : Γ ⊢[PRAAx] integerRect Z m p)
    (fe : Γ ⊢[PRAAx] matEq (matMul F E b d a) G b a)
    (fu : Γ ⊢[PRAAx] matEq (matMul F U b d m) P b m)
    (fe' : Γ ⊢[PRAAx] matEq (matMul F' E b d a) H b a)
    (ft : Γ ⊢[PRAAx] matEq (matMul F' T b d d) F b d)
    (id : Γ ⊢[PRAAx] matEq (identityMat d) (matAdd T (scaleMat (natCode M) R d d) d d) d d)
    (eq : Γ ⊢[PRAAx] matEq (matMul G X b a p)
      (scaleMat (natCode M) (matMul P Z b m p) b p) b p) :
    let Y := lift E X U Z d a m p M
    Γ ⊢[PRAAx] integerRect Y d p ⋏ matEq (matMul F Y b d p) (zeroMat b p) b p ⋏
      matEq (matMul H X b a p) (scaleMat (natCode M)
        (matMul F' (matAdd (matMul U Z d m p) (matMul R Y d d p) d p) b d p) b p) b p := by
  intro Y
  let A := matMul U Z d m p
  let B := matMul R Y d d p
  let s := natCode M
  have fy := kernel fe fu eq
  refine .andI (integer_add (integer_mul ie ix) (integer_neg (integer_scale M (integer_mul iu iz))))
    (.andI fy ?_)
  have split := matEq_trans (matEq_symm (matAdd_sub_cancel (matMul E X d a p) (scaleMat s A d p) d p))
    (matAdd_comm (Γ := Γ) Y _ d p)
  refine matEq_trans (matMul_congr_left X b a p (matEq_symm fe'))
    (matEq_trans (matMul_assoc F' E X b d a p) (matEq_trans (matMul_congr_right F' b d p split) ?_))
  refine matEq_trans (matMul_add_right F' _ Y b d p)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ b p) (on_kernel ft id fy)) ?_)
  exact matEq_trans (matEq_symm (matMul_add_right F' _ _ b d p))
    (matEq_trans (matMul_congr_right F' b d p (matEq_symm (scaleMat_add s A B d p)))
      (scaleMat_mul_left s F' _ b d p))

#print axioms integer_coordinates
#print axioms image

end LeanProofs.IPRA.Analysis.RationalFrameTransport
