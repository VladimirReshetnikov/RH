import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelLink
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelTest

/-! # Dividing a product from complementary kernels

If SY = mV and Z belongs to the kernel of T on A, then YZ lies
in the successive kernels of T and S. These recover mA, so the
kernel of Y on A supplies an integral quotient in A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S R m H I J L Y V Z : PTm n}

theorem paired_kernel_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (link : Γ ⊢[PRAAx] kernelLink E d S m Y V)
    (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (mz : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d Z) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d Y m) d Z := by
  have rev := kernelPair_swap ord.andE₁.andE₁ pair
  unfold kernelPair at rev
  ipra_rcases rev as ⟨is',it,ir,hm,eq,bez⟩
  unfold kernelLink at link
  ipra_rcases link as ⟨iy,iv,div⟩
  have mem := (kernel_image ord a it hm iz mz).andE₁
  have hit := kernel_multiple ord (kernel_full ord a it hm) is' hm iy iv div iz mz
  exact (kernel_scale_iff ord a hm iy iz mem).iffMpr
    (paired_dilation ord a is' it ir hm eq bez (integer_product ord.andE₂.andE₁ iy iz) hit)

theorem paired_kernel_quotient (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (link : Γ ⊢[PRAAx] kernelLink E d S m Y V)
    (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (mz : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d Z) :
    let W := kernelValue E A d Y m Z
    Γ ⊢[PRAAx] integerRect W d one ⋏ latticeMem A d W ⋏
      matEq (algMul E d Y Z) (scaleMat (natCode m) W d one) d one :=
  (kernel_image ord a link.andE₁ pair.andE₂.andE₂.andE₂.andE₁ iz
    (paired_kernel_member ord a pair link iz mz)).andE₂

#print axioms paired_kernel_member
#print axioms paired_kernel_quotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
