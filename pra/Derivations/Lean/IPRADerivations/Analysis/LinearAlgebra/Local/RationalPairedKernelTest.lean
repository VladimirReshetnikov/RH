import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBezout
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealDilation

/-! # Two complementary restrictions recover a dilation

Membership in the successive kernels forces TX, SX and RX into
mA, with ST = mR. Together with mX these four multiples recover X
in mA by the given Bézout relation. Conversely mA always satisfies
both tests when ST = mR. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem latticeMem_congr product_of_code_zero code_zero_of_product)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat scaleMat_mul_right)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S R m H I J L X : PTm n}

theorem paired_dilation (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (bez : Γ ⊢[PRAAx] bezoutFour E e d T S R m H I J L)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E (idealKernel E A d S m) d T m) d X) :
    Γ ⊢[PRAAx] latticeMem (scaleMat (natCode m) A d d) d X := by
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  ipra_rcases kernel_image ord (kernel_full ord a is' hm) it hm ix mx as ⟨ms,iy,my,tx⟩
  ipra_rcases kernel_image ord a is' hm ix ms as ⟨ma,iz,mz,sx⟩
  ipra_rcases paired_quotient ord a it is' hm eq ix mx as ⟨iw,mw,rx⟩
  have ya := (kernel_image ord a is' hm iy my).andE₁
  exact ideal_bezout ord (dilation_full ord a hm) ix it is' ir bez
    (member_of_scale a.andE₁ a.andE₂.andE₁ hm hd (integer_scale m ix) ix ma (matEq_refl _ _ _))
    (member_of_scale a.andE₁ a.andE₂.andE₁ hm hd (integer_product base it ix) iy ya tx)
    (member_of_scale a.andE₁ a.andE₂.andE₁ hm hd (integer_product base is' ix) iz mz sx)
    (member_of_scale a.andE₁ a.andE₂.andE₁ hm hd (integer_product base ir ix) iw mw rx)

theorem paired_test (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (bez : Γ ⊢[PRAAx] bezoutFour E e d T S R m H I J L)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E (idealKernel E A d S m) d T m) d X)
      (latticeMem (scaleMat (natCode m) A d d) d X) := by
  refine .iffI (.impI (paired_dilation ord.wk a.wk it.wk is'.wk ir.wk hm.wk eq.wk bez.wk ix.wk Prf.hyp0))
    (.impI ?_)
  have b := dilation_full ord a hm
  have p := product_of_code_zero b.andE₁.wk b.andE₂.andE₁.wk ix.wk Prf.hyp0
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have iy := integer_mul a.andE₁.wk p.andE₁
  have my := code_zero_of_product a.andE₁.wk a.andE₂.andE₁.wk hd.wk iy p.andE₁ (matEq_refl _ _ _)
  have h := paired_contains ord.wk a.wk it.wk is'.wk ir.wk hm.wk eq.wk iy my
  have k := kernel_full ord (kernel_full ord a is' hm) it hm
  have e' := matEq_trans p.andE₂ (scaleMat_mul_right (natCode m) A _ d d one)
  exact latticeMem_congr k.andE₁.wk k.andE₂.andE₁.wk hd.wk (integer_scale m iy) ix.wk (matEq_symm e') h

#print axioms paired_dilation
#print axioms paired_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
