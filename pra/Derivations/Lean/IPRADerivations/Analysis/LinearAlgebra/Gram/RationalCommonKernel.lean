import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldCut

/-! # Field generators of the common columns

The block scan produces a projection onto the simultaneous kernel
of the difference and test maps. The integral cut supplies a
rational basis of its image. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (kernel_field projection_fixed stack_zero unstack_zero stack_field)
open RationalBlockTriangular (subst_zeroMat)
open RationalExceptionalImage (certificate)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a P H U V G m τ M f R k w h : PTm n}

def commonMap (U V G k w h : PTm n) :=
  let b := k*h
  RationalBlockRank.projection (vcatMat (matSub U V b b) G b (w*h) b) (k+w) k h

theorem common_kernel (x : Cut n)
    (field : Γ ⊢[PRAAx] isRatField E a h)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k h V)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a w k h G) :
    let b := k*h
    let e := w*h
    let Z := commonMap U V G k w h
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f) →
    (Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q) →
    (Γ ⊢[PRAAx] isBlockAlgMat E a k k h Z ⋏
      matEq (matMul Z x.common b b x.p) x.common b x.p ⋏
      matEq (matMul x.common (x.commonCoords Z b m b) b x.p b) Z b b) := by
  intro b e Z sp pp data cert
  have dim : Γ ⊢[PRAAx] (k+w)*h ≐ k*h+w*h := by ipra_ring
  have proj := kernel_field field (stack_field (isBlockAlgMat_sub hu hv) hg)
  have vanish := proj.andE₂
  ipra_rw [dim] at vanish using [subst_matEq,subst_matMul,subst_zeroMat]
  have parts := unstack_zero vanish
  have xy := x.kernel data
  have kill := stack_zero xy.andE₁ xy.andE₂
  refine .andI proj.andE₁ (.andI ?_ (x.span sp pp data cert parts.andE₁ parts.andE₂))
  change Γ ⊢[PRAAx] matEq (matMul (vcatMat (matSub U V b b) G b e b) x.common
    (k*h+w*h) b x.p) _ (k*h+w*h) x.p at kill
  ipra_rw [← dim] at kill using [subst_matEq,subst_matMul,subst_zeroMat]
  exact projection_fixed kill

#print axioms common_kernel

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
