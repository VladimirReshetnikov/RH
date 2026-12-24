import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComaximalSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealCriterion

/-! # Successive kernels of multipliers with product mR

Every mX from the original ideal passes both tests since its first
quotient TX satisfies S(TX) = m(RX). Conversely, for a member X
of the double kernel, the successive quotients Y and W satisfy
TX = mY and SY = mW. Cancelling m gives RX = mW. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S R m X : PTm n}

theorem kernel_scaled (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d (scaleMat (natCode m) X d one) :=
  kernel_member ord a it hm (integer_scale m ix)
    (ideal_scale m a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ix mx)
    (integer_product ord.andE₂.andE₁ it ix) (ideal_left ord a it ix mx)
    (scaleMat_mul_left (natCode m) (regRep E d T) X d d one)

theorem paired_contains (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (idealKernel E A d S m) d T m) d
      (scaleMat (natCode m) X d one) :=
  kernel_member ord (kernel_full ord a is' hm) it hm (integer_scale m ix)
    (kernel_scaled ord a is' hm ix mx) (integer_product ord.andE₂.andE₁ it ix)
    (kernel_multiple ord a is' hm it ir eq ix mx)
    (scaleMat_mul_left (natCode m) (regRep E d T) X d d one)

theorem paired_quotient (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E (idealKernel E A d S m) d T m) d X) :
    let W := kernelValue E A d S m (kernelValue E (idealKernel E A d S m) d T m X)
    Γ ⊢[PRAAx] integerRect W d one ⋏ latticeMem A d W ⋏
      matEq (algMul E d R X) (scaleMat (natCode m) W d one) d one := by
  intro W
  let Y := kernelValue E (idealKernel E A d S m) d T m X
  ipra_rcases kernel_image ord (kernel_full ord a is' hm) it hm ix mx as ⟨_,iy,my,tx⟩
  ipra_rcases kernel_image ord a is' hm iy my as ⟨_,iw,mw,sy⟩
  have rx := right_factor_transfer ord.andE₁.andE₁.andE₁ hm eq
    (scaleMat_mul_left (natCode m) (regRep E d S) Y d d one) tx
  exact .andI iw (.andI mw (matEq_trans rx sy))

#print axioms kernel_scaled
#print axioms paired_contains
#print axioms paired_quotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
