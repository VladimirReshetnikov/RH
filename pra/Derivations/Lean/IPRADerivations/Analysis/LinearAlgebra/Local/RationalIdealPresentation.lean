import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProductResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # An ideal member and a multiplier testing divisibility -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalBlockTriangular (zeroMat)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integer_zero)
open RationalMatrixAlgebra (identityMat)

/-- The column X belongs to A and Y sends A into m times the order.
Their product divided by m is one modulo k. -/
structure IdealPresentation (M : PRAModel) (x : M.V) (E e d A m k X Y : PTm 1) : Prop where
  positive : le one m ∈ theory M x
  residue : ∃ G W, productResidue E e d m k X Y G W ∈ theory M x
  member : latticeMem A d X ∈ theory M x
  test : ∀ {Z}, integerRect Z d one ∈ theory M x → latticeMem A d Z ∈ theory M x →
    ∃ U, kernelLink E d Y m Z U ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D A m k X Y : PTm 1}

theorem IdealPresentation.integral (h : IdealPresentation M x E e d A m k X Y) :
    integerRect X d one ∈ theory M x ∧ integerRect Y d one ∈ theory M x := by
  obtain ⟨_,_,r⟩ := h.residue
  exact ⟨ipra_fact [r] => r.andE₁, ipra_fact [r] => r.andE₂.andE₁⟩

theorem order_presentation (ord : orderData E e d D ∈ theory M x) (hk : le one k ∈ theory M x) :
    IdealPresentation M x E e d (identityMat d) k k e (scaleMat (natCode k) e d one) := by
  refine ⟨hk,⟨e,zeroMat d one,?_⟩,?_,?_⟩
  · ipra_derive [ord]
    have ie := ord.andE₂.andE₂.andE₁
    have c := ord.andE₁.andE₁
    unfold productResidue
    refine ipra_and [ie,integer_scale k ie,ie,integer_zero d one,?_,?_]
    · ipra_alg_expr c
    · ipra_mat_expr
  · exact ipra_fact [ord] => order_member ord ord.andE₂.andE₂.andE₁
  · intro Z iz _
    refine ⟨Z,?_⟩
    ipra_derive [ord,iz]
    unfold kernelLink
    refine ipra_and [iz,iz,?_]
    have c := ord.andE₁.andE₁
    ipra_alg_expr c

#print axioms IdealPresentation.integral
#print axioms order_presentation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
