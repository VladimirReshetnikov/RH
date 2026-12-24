import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelLinkFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPencil
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelNormPair

/-! # A norm certificate from two complementary solutions

Suppose SZ = mC and SB = mW with W = e − Z and ZW = mF.
Combine the two pairs with weights Z and W. The resulting solution
multiplies mZ + SW to m times a column congruent to e modulo m. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
set_option maxHeartbeats 1500000
open RationalCoupled (algMul_comm)
open RationalBlockTriangular (subst_matAdd)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d T S R m Z B C F : PTm n}

theorem link_patch (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one)
    (st : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (h : Γ ⊢[PRAAx] kernelLink E d S m Z C)
    (k : Γ ⊢[PRAAx] kernelLink E d S m B (matSub e Z d one))
    (iF : Γ ⊢[PRAAx] integerRect F d one)
    (zw : Γ ⊢[PRAAx] matEq (algMul E d Z (matSub e Z d one)) (scaleMat (natCode m) F d one) d one) :
    let W := matSub e Z d one
    let Y := blend E d Z B Z W
    let V := blend E d C W Z W
    Γ ⊢[PRAAx] kernelNormPair E e d T S m (pencil E d S m Z W) Y (blend E d T R Z W) V
      (blend E d Y V Z W) (algMul E d F (patchError e d B C)) := by
  intro W Y V
  have iz := h.andE₁
  have iw := k.andE₂.andE₁
  have ts := RationalMatrixAlgebra.matEq_trans (algMul_comm c T S) st
  have x := pencil_link c base is' it ir ts iz iw
  have y := link_blend c base h k iz iw
  have g := integer_blend base y.andE₁ y.andE₂.andE₁ iz iw
  have w := integer_product base iF (integer_patchError ie k.andE₁ h.andE₂.andE₁)
  exact ipra_and [x.andE₁,y.andE₁,x.andE₂.andE₁,y.andE₂.andE₁,g,w,x.andE₂.andE₂,
    y.andE₂.andE₂,pencil_product Z W c y,patch_unit B C c zw]

#print axioms link_patch

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
