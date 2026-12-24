import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMissingColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderMaximalAt
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest

/-! # A computed member outside the multiplication kernel

If every basis column of A were in its kernel, the whole ideal
would pass the test. Local maximality excludes this when the
multiplier is nonzero modulo p. Read the first failing column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff mem_neg_iff)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalBorderScale (border)
open RationalCosetCode (columnsIn missingColumn subst_missingColumn missingColumn_spec)
open RationalLatticeBox (integer_column)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

def outsideMember {n : ℕ} (E A d T p : PTm n) :=
  colOfMat A (missingColumn (idealKernel E A d T p) A d d) d

ipra_subst outsideMember [subst_colOfMat,subst_missingColumn,subst_idealKernel]

variable {M : PRAModel} {x : M.V} {E e d D A T p : PTm 1}

theorem MaximalAt.outside (h : MaximalAt M x E d p) (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (it : integerRect T d one ∈ theory M x) (off : latticeMem (border p d) d T ∉ theory M x) :
    let S := outsideMember E A d T p
    integerRect S d one ∈ theory M x ∧ latticeMem A d S ∈ theory M x ∧
      latticeMem (idealKernel E A d T p) d S ∉ theory M x := by
  have miss : columnsIn (idealKernel E A d T p) A d d ∉ theory M x := by
    intro inc
    obtain ⟨Y,iy,my,out⟩ := h.witness ord hp a it off
    apply out
    ipra_derive [ord,a,hp,it,iy,my,inc]
    have k := kernel_full ord a it hp
    exact (kernel_scale_iff ord a hp it iy my).iffMp (subideal_member ord a k inc iy my).andE₁
  obtain ⟨hj,fail⟩ := mem_and_iff.mp (ipra_fact [no := mem_neg_iff.mpr miss] => missingColumn_spec no)
  exact ⟨ipra_fact [a,hj] => integer_column a.andE₁ hj,
    ipra_fact [ord,a,hj] => ideal_column ord a hj,mem_neg_iff.mp fail⟩

#print axioms subst_outsideMember
#print axioms MaximalAt.outside

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
