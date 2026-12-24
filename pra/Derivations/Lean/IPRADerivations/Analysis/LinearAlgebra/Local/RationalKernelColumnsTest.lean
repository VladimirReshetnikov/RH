import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelReplacement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealSize

/-! # A finite column test for containment of two kernels on the order

Testing the generators of the first kernel suffices because every
member has integral coordinates in those generators. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open BooleanBits (Bit)
open GeneratedModels (theory mem_iff_iff of_derivation)
open ModelCompleteness (PRAModel)
open RationalCosetCode (columnsIn columnsIn_iff columnsBit subst_columnsBit columnsBit_cases columnsBit_iff)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (identityMat subst_identityMat)

def kernelLeBit {n : ℕ} (E d p T V : PTm n) :=
  columnsBit (idealKernel E (identityMat d) d V p) (idealKernel E (identityMat d) d T p) d d

ipra_subst kernelLeBit [subst_columnsBit,subst_idealKernel,subst_identityMat]

theorem kernelLeBit_cases {n : ℕ} {Γ : List (Fm PTm n)} (E d p T V : PTm n) :
    Γ ⊢[PRAAx] Bit (kernelLeBit E d p T V) :=
  columnsBit_cases _ _ _ _

variable {M : PRAModel} {x : M.V} {E e d D p T V : PTm 1}

theorem kernelLE_iff (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (it : integerRect T d one ∈ theory M x) (iv : integerRect V d one ∈ theory M x) :
    KernelLE M x E d p T V ↔
      columnsIn (idealKernel E (identityMat d) d V p) (idealKernel E (identityMat d) d T p) d d ∈
        theory M x := by
  have kt := ipra_fact [ord,it,hp] => kernel_full ord (order_ideal ord) it hp
  constructor
  · intro inc
    refine columnsIn_iff.mpr ?_
    intro j hj
    exact inc _ (ipra_fact [kt,hj] => integer_column kt.andE₁ hj)
      (ipra_fact [ord,kt,hj] => ideal_column ord kt hj)
  intro cols X ix mx
  ipra_derive [ord,kt,iv,hp,cols,ix,mx]
  exact (subideal_member ord kt (kernel_full ord (order_ideal ord) iv hp) cols ix mx).andE₁

theorem kernelLeBit_iff (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (it : integerRect T d one ∈ theory M x) (iv : integerRect V d one ∈ theory M x) :
    (kernelLeBit E d p T V ≐ one) ∈ theory M x ↔ KernelLE M x E d p T V :=
  (mem_iff_iff.mp (of_derivation (M := M) (x := x) .nil (columnsBit_iff
    (idealKernel E (identityMat d) d V p) (idealKernel E (identityMat d) d T p) d d))).trans
    (kernelLE_iff ord hp it iv).symm

#print axioms subst_kernelLeBit
#print axioms kernelLeBit_cases
#print axioms kernelLE_iff
#print axioms kernelLeBit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
