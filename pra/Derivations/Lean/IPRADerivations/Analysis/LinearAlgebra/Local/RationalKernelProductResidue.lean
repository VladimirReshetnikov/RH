import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelLinkPatch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry

/-! # Separating the kernel modulus from the precision of the product

The kernel tests use m. The quotient of XY by m can be forced
to be one modulo a different integer k. Only the idempotent
splitting uses k. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul)
open RationalCoupled (algMul_comm)
open RationalMatrixTraceAndProjectors (matSub)

def productResidue {n : ℕ} (E e d m k X Y G W : PTm n) :=
  integerRect X d one ⋏ integerRect Y d one ⋏ integerRect G d one ⋏ integerRect W d one ⋏
    matEq (algMul E d X Y) (scaleMat (natCode m) G d one) d one ⋏
    matEq G (matAdd e (scaleMat (natCode k) W d one) d one) d one

ipra_subst productResidue [subst_integerRect,subst_matEq,subst_algMul,subst_scaleMat,
  subst_natCode,subst_matAdd]

def kernelGenerators {n : ℕ} (E e d T S m k X Y U V G W : PTm n) :=
  kernelLink E d T m X U ⋏ kernelLink E d S m Y V ⋏ productResidue E e d m k X Y G W

ipra_subst kernelGenerators [subst_kernelLink,subst_productResidue]

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T S R m k X Y U V G W : PTm n} {H I J L Z B C F : PTm n}

theorem generator_patch (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (h : Γ ⊢[PRAAx] kernelLink E d S m Z C)
    (j : Γ ⊢[PRAAx] kernelLink E d S m B (matSub e Z d one))
    (iF : Γ ⊢[PRAAx] integerRect F d one)
    (zw : Γ ⊢[PRAAx] matEq (algMul E d Z (matSub e Z d one)) (scaleMat (natCode k) F d one) d one) :
    let A := matSub e Z d one
    let Y := blend E d Z B Z A
    let V := blend E d C A Z A
    Γ ⊢[PRAAx] kernelGenerators E e d T S m k (pencil E d S m Z A) Y (blend E d T R Z A) V
      (blend E d Y V Z A) (algMul E d F (patchError e d B C)) := by
  intro A Y V
  have c := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  unfold kernelPair at pair
  ipra_rcases pair as ⟨it,is',ir,_,st,_⟩
  have ts := RationalMatrixAlgebra.matEq_trans (algMul_comm c T S) st
  have x := pencil_link c base is' it ir ts h.andE₁ j.andE₂.andE₁
  have y := link_blend c base h j h.andE₁ j.andE₂.andE₁
  have g := integer_blend base y.andE₁ y.andE₂.andE₁ h.andE₁ j.andE₂.andE₁
  have w := integer_product base iF (integer_patchError ie j.andE₁ h.andE₂.andE₁)
  exact ipra_and [x,y,x.andE₁,y.andE₁,g,w,pencil_product Z A c y,patch_unit B C c zw]

#print axioms subst_productResidue
#print axioms subst_kernelGenerators

#print axioms generator_patch

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
