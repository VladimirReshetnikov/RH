import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoRowSelector
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedValues


/-! # One independent test block on the extra columns

The projection of the test map and its values on the extra
columns have the same rational image. When the latter has
one field dimension, an entire block is independent. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_comm isBlockAlgMat isBlockAlgMat_sub
  isBlockAlgMat_matMul)
open RationalBlockRank (kernel_field projection row_det select_row)
open RationalExceptionalImage (certificate)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V G m τ M f E a k h R : PTm n}

private theorem select_at {A X Y L q : PTm n}
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a two k h A)
    (eq : Γ ⊢[PRAAx] matEq A (matMul R Y (two*h) q (k*h)) (two*h) (k*h))
    (back : Γ ⊢[PRAAx] matEq (matMul A X (two*h) (k*h) q) R (two*h) q)
    (left : Γ ⊢[PRAAx] matEq (matMul L R q (two*h) q) (identityMat q) q q)
    (width : Γ ⊢[PRAAx] q ≐ h) :
    Γ ⊢[PRAAx] row_det R zero h ⋎ row_det R one h := by
  ipra_rw [width] at eq using [subst_matEq,subst_matMul]
  ipra_rw [width] at back using [subst_matEq,subst_matMul]
  ipra_rw [width] at left using [subst_matEq,subst_matMul,subst_identityMat]
  exact select_row field hh ha eq back left

theorem single_block (x : Cut n) (hh : Γ ⊢[PRAAx] le one h)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a two k h G) :
    let b := k*h
    let e := two*h
    let A := matMul G x.extra e b x.q
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f) →
    (Γ ⊢[PRAAx] certificate A R e x.q) →
    (Γ ⊢[PRAAx] matEq A R e x.q) →
    (Γ ⊢[PRAAx] x.q ≐ h) →
    (Γ ⊢[PRAAx] row_det R zero h ⋎ row_det R one h) := by
  intro b e A sp pp data cert vals width
  have proj := kernel_field field (isBlockAlgMat_sub hu hv)
  have linear := isBlockAlgMat_matMul (isRatField_comm field).andE₁ hg proj.andE₁
  have span := x.projected_values field hu hv sp pp data
  let Z := projection (matSub U V b b) k k h
  have eq := matEq_trans span.andE₁ (matMul_congr_left (x.extraCoords Z b m b) e x.q b vals)
  have back := matEq_trans span.andE₂ vals
  have left := matEq_trans (matMul_congr_right _ x.q e x.q (matEq_symm vals)) (test_inverse cert)
  exact select_at field hh linear eq back left width

#print axioms single_block

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
