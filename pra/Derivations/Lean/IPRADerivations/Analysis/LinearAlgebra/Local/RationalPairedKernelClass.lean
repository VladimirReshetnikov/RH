import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelTest

/-! # Paired multiplication kernels preserve the ideal class

Apply the membership equivalence to the generators on each side.
The two inclusions identify the class of the double kernel with
the class of the dilation mA. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem subst_latticeMem code_zero_of_product)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq subst_matEq matEq_symm)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNegacyclic (integer_standard)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul colOfMat subst_colOfMat matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S R m H I J L j : PTm n}

theorem ideal_column (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] latticeMem A d (colOfMat A j d) :=
  code_zero_of_product a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    (integer_column a.andE₁ hj) (integer_standard hj) (matEq_symm (matMul_stdCol A d d j hj))

theorem paired_class (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (bez : Γ ⊢[PRAAx] bezoutFour E e d T S R m H I J L) :
    Γ ⊢[PRAAx] classIndex E e d D (idealKernel E (idealKernel E A d S m) d T m) ≐
      classIndex E e d D A := by
  have k := kernel_full ord (kernel_full ord a is' hm) it hm
  have p := dilation_full ord a hm
  refine (class_of_columns ord k p ?_ ?_).eqTrans (dilation_class ord a hm)
  all_goals
    unfold columnsIn
    ipra_enter [hj] with [ord,a,it,is',ir,hm,eq,bez,k,p] using [subst_orderData,subst_fullIdeal,
      subst_integerRect,subst_matEq,subst_algMul,subst_scaleMat,subst_natCode,subst_bezoutFour,
      subst_idealKernel,subst_latticeMem,subst_colOfMat]
  · exact (paired_test ord a it is' ir hm eq bez (integer_column p.andE₁ hj)).iffMpr
      (ideal_column ord p hj)
  · exact (paired_test ord a it is' ir hm eq bez (integer_column k.andE₁ hj)).iffMp
      (ideal_column ord k hj)

#print axioms ideal_column
#print axioms paired_class

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
