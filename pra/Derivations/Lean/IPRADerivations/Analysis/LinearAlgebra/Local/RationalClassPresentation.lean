import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationWitness

/-! # Presentation search on the canonical representative of an ideal -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

structure ClassModulus (M : PRAModel) (x : M.V) (E e d D k : PTm 1) : Prop where
  positive : le one k ∈ theory M x
  contains : ∀ {j}, (classBit E e d D j ≐ one) ∈ theory M x →
    latticeMem (classBasis d D j) d (scaleMat (natCode k) e d one) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D A m k X Y : PTm 1} {j : PTm 1}

theorem class_modulus (ord : orderData E e d D ∈ theory M x) :
    ClassModulus M x E e d D (classDenominator d D) := by
  constructor
  · ipra_derive []
    exact classDenominator_pos d D
  · intro j on
    exact ipra_fact [ord,on] => class_denominator ord on

theorem IdealPresentation.canonical (h : IdealPresentation M x E e d A m k X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (c : ClassModulus M x E e d D k) :
    presentationFound E e d (classBasis d D (classIndex E e d D A)) k ∈ theory M x := by
  have idx := ipra_fact [ord,a] => class_list ord a
  obtain ⟨on,hit⟩ := mem_and_iff.mp (mem_and_iff.mp idx).2
  have b := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁
  have mem := c.contains on
  obtain ⟨_,_,w⟩ := h.transfer ord a b c.positive mem hit
  exact w.found ord b mem

theorem class_presentation (ord : orderData E e d D ∈ theory M x)
    (c : ClassModulus M x E e d D k) (on : (classBit E e d D j ≐ one) ∈ theory M x)
    (found : presentationFound E e d (classBasis d D j) k ∈ theory M x) :
    let A := classBasis d D j
    IdealPresentation M x E e d A k k (presentationX E e d A k) (presentationY E e d A k) :=
  presentation_witness ord (ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁) c.positive found

#print axioms class_modulus
#print axioms IdealPresentation.canonical
#print axioms class_presentation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
