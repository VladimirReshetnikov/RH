import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

/-! # Integral witnesses from a frame in a rational image

Both summands lie in the span of B, where K D acts as the identity.
Their coordinates under D are integral even when the coefficients
expressing them in B are only rational. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFrameObstruction

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_mul integer_add)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D F' H J K L M Q R U V X Y Z a c d k m p r u : PTm n}

def combination (U Z R Y d m p : PTm n) :=
  matAdd (matMul U Z d m p) (matMul R Y d d p) d p

ipra_subst combination [subst_matAdd,subst_matMul]

theorem fixed_combination (Z p : PTm n)
    (fixed : Γ ⊢[PRAAx] matEq (matMul K (matMul D B r d u) d r u) B d u)
    (ul : Γ ⊢[PRAAx] matEq U (matMul B L d u m) d m)
    (ry : Γ ⊢[PRAAx] matEq (matMul R Y d d p) (matMul B V d u p) d p) :
    let W := combination U Z R Y d m p
    Γ ⊢[PRAAx] matEq (matMul K (matMul D W r d p) d r p) W d p := by
  intro W
  let T := matAdd (matMul L Z u m p) V u p
  have image := matEq_trans (matAdd_congr_matEq
    (matEq_trans (matMul_congr_left Z d m p ul) (matMul_assoc B L Z d u m p)) ry)
    (matEq_symm (matMul_add_right B _ V d u p))
  have proj := matEq_trans (matMul_assoc K D B d r d u) fixed
  refine matEq_trans (matEq_symm (matMul_assoc K D W d r d p)) ?_
  refine matEq_trans (matMul_congr_right _ d d p image) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ B T d d u p))
    (matEq_trans (matMul_congr_left T d u p proj) (matEq_symm image))

theorem witnesses
    (id : Γ ⊢[PRAAx] integerRect D r d) (ij : Γ ⊢[PRAAx] integerRect J u r)
    (ic : Γ ⊢[PRAAx] integerRect C k u) (iu : Γ ⊢[PRAAx] integerRect U d m)
    (iz : Γ ⊢[PRAAx] integerRect Z m p) (ir : Γ ⊢[PRAAx] integerRect R d d)
    (iy : Γ ⊢[PRAAx] integerRect Y d p)
    (ka : Γ ⊢[PRAAx] matEq (matMul K A d r r) (matMul B J d u r) d r)
    (fixed : Γ ⊢[PRAAx] matEq (matMul K (matMul D B r d u) d r u) B d u)
    (fb : Γ ⊢[PRAAx] matEq (matMul F' B c d u) (matMul Q C c k u) c u)
    (ul : Γ ⊢[PRAAx] matEq U (matMul B L d u m) d m)
    (ry : Γ ⊢[PRAAx] matEq (matMul R Y d d p) (matMul B V d u p) d p)
    (hx : Γ ⊢[PRAAx] matEq (matMul H X c a p)
      (scaleMat (natCode M) (matMul F' (combination U Z R Y d m p) c d p) c p) c p) :
    let T := matMul D (combination U Z R Y d m p) r d p
    let S := matMul C J k u r
    let G := matMul F' K c d r
    Γ ⊢[PRAAx] integerRect T r p ⋏ integerRect S k r ⋏
      matEq (matMul H X c a p) (scaleMat (natCode M) (matMul G T c r p) c p) c p ⋏
      matEq (matMul G A c r r) (matMul Q S c k r) c r := by
  intro T S G
  have iw := integer_add (integer_mul iu iz) (integer_mul ir iy)
  refine .andI (integer_mul id iw) (.andI (integer_mul ic ij) (.andI ?_ ?_))
  · have back := matEq_trans (matMul_assoc F' K T c d r p)
      (matMul_congr_right F' c d p (fixed_combination Z p fixed ul ry))
    exact matEq_trans hx (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm back))
  refine matEq_trans (matMul_assoc F' K A c d r r) ?_
  refine matEq_trans (matMul_congr_right F' c d r ka) ?_
  exact matEq_trans (matEq_symm (matMul_assoc F' B J c d u r))
    (matEq_trans (matMul_congr_left J c u r fb) (matMul_assoc Q C J c k u r))

#print axioms fixed_combination
#print axioms witnesses

end LeanProofs.IPRA.Analysis.RationalFrameObstruction
