import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeImageTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealSize

/-! # Testing the multiplier of an ideal presentation on the basis columns -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_iff_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalCosetCode (latticeMem columnsIn_iff columnsBit columnsBit_iff)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {E e d D A m Y : PTm 1}

theorem presentation_test_iff (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (hm : le one m ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) :
    (columnsBit (idealKernel E (identityMat d) d Y m) A d d ≐ one) ∈ theory M x ↔
      ∀ {Z}, integerRect Z d one ∈ theory M x → latticeMem A d Z ∈ theory M x →
        ∃ U, kernelLink E d Y m Z U ∈ theory M x := by
  refine (mem_iff_iff.mp (of_derivation (M := M) (x := x) .nil
    (columnsBit_iff (idealKernel E (identityMat d) d Y m) A d d))).trans ?_
  constructor
  · intro cols Z iz mz
    refine ⟨kernelValue E (identityMat d) d Y m Z, ?_⟩
    ipra_derive [ord,a,hm,iy,cols,iz,mz]
    have k := kernel_full ord (order_ideal ord) iy hm
    have h := kernel_image ord (order_ideal ord) iy hm iz
      (subideal_member ord a k cols iz mz).andE₁
    exact .andI iz (.andI h.andE₂.andE₁ h.andE₂.andE₂.andE₂)
  intro test
  refine columnsIn_iff.mpr ?_
  intro j hj
  obtain ⟨U,h⟩ := test (ipra_fact [a,hj] => integer_column a.andE₁ hj)
    (ipra_fact [ord,a,hj] => ideal_column ord a hj)
  ipra_derive [ord,hm,iy,h]
  unfold kernelLink at h
  ipra_rcases h as ⟨iz,iu,eq⟩
  exact kernel_member ord (order_ideal ord) iy hm iz (order_member ord iz) iu
    (order_member ord iu) eq

#print axioms presentation_test_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
