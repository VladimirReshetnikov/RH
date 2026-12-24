import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowDivision

/-! # Recognizing the image of a multiplication step

On an occupied target, one comparison of coset codes detects precisely
when the computed preimage is an admissible source returning that row. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCosetCode (code subst_code)

variable {n : ℕ}

def rowTestBit (E e d D T m v j l : PTm n) :=
  let C := classBasis d D j
  let K := idealKernel E C d T m
  eqb (code K d (blockValue e d D C v l)) (code K d (zeroMat d one))

ipra_subst rowTestBit {a} [subst_eqb,subst_code,subst_idealKernel,subst_classBasis,
  subst_blockValue,subst_zeroMat]

theorem rowTestBit_cases {Δ : List (Fm PTm n)} (E e d D T m v j l : PTm n) :
    Δ ⊢[PRAAx] Bit (rowTestBit E e d D T m v j l) :=
  Common.eqb_zero_or_one _ _

theorem rowTestBit_iff {Δ : List (Fm PTm n)} (E e d D T m v j l : PTm n) :
    Δ ⊢[PRAAx] Fm.iff (rowTestBit E e d D T m v j l ≐ one) (rowTest E e d D T m v j l) :=
  .iffI (.impI (Common.eq_of_eqb Prf.hyp0)) (.impI (eqb_of_eq Prf.hyp0))

variable {Γ : List (Fm PTm 1)} {E e d D A T S R m H I J L v i j k l : PTm 1}

theorem rowTestBit_image (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (h : Γ ⊢[PRAAx] classRow E e d D v j l ≐ one) :
    let i := kernelAddress E e d D T m j
    let k := classPull E e d D T m v j l
    Γ ⊢[PRAAx] Fm.iff (rowTestBit E e d D T m v j l ≐ one)
      ((classRow E e d D v i k ≐ one) ⋏ le (kernelDegree E A d T m * classSize E e d D v i k) v ⋏
        (classPush E e d D T S m v i k ≐ l)) := by
  intro i k
  have hj := ((classRow_iff _ _ _ _ _ _ _).iffMp h).andE₁
  have addr := (kernel_source ord pair hj).andE₂.andE₁
  refine (rowTestBit_iff _ _ _ _ _ _ _ _ _).iffTrans (.iffI ?_ ?_)
  · ipra_enter [test] with [ord,a,pair,h]
    ipra_rcases class_division ord a pair h test as ⟨on,fit,_,back⟩
    exact ipra_and [on,fit,back]
  · ipra_enter [src] with [ord,a,pair,addr]
    have test := (class_product ord a pair src.andE₁ src.andE₂.andE₁).andE₂.andE₁
    ipra_rw [addr,src.andE₂.andE₂] at test using [subst_rowTest]
    exact test

#print axioms subst_rowTestBit
#print axioms rowTestBit_cases
#print axioms rowTestBit_iff
#print axioms rowTestBit_image

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
