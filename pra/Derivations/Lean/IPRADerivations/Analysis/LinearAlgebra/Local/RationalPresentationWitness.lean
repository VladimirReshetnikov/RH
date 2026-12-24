import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationSearch
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationResidue

/-! # Correctness and completeness of bounded presentation search -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open RationalLatticeBox (pair_integral pair_word)

variable {M : PRAModel} {x : M.V} {E e d D A m X Y : PTm 1}

theorem presentation_witness (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (hm : le one m ∈ theory M x)
    (hit : presentationFound E e d A m ∈ theory M x) :
    IdealPresentation M x E e d A m m (presentationX E e d A m) (presentationY E e d A m) := by
  obtain ⟨ix,iy⟩ := mem_and_iff.mp (of_derivation (M := M) (x := x) .nil
    (pair_integral d (m*m) (presentationIndex E e d A m)))
  exact (presentationTrial_iff ord a hm ix iy).mp (ipra_fact [hit] => presentation_found_trial hit)

theorem IdealPresentation.found (h : IdealPresentation M x E e d A m m X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (mem : latticeMem A d (scaleMat (natCode m) e d one) ∈ theory M x) :
    presentationFound E e d A m ∈ theory M x := by
  have hm := h.positive
  have pair := ipra_fact [hm] => pair_word d X Y (Common.one_le_mul m m hm hm)
  obtain ⟨bound,r⟩ := mem_and_iff.mp pair
  obtain ⟨f,g⟩ := mem_and_iff.mp r
  let j := pairT (RationalLatticeBox.rectKey X d one (m*m)) (RationalLatticeBox.rectKey Y d one (m*m))
  obtain ⟨ip,iq⟩ := mem_and_iff.mp (of_derivation (M := M) (x := x) .nil (pair_integral d (m*m) j))
  have w := h.of_residue ord a mem ip iq f g
  have test := (presentationTrial_iff ord a hm ip iq).mpr w
  exact ipra_fact [bound,test] => presentation_found bound test

theorem presentationFound_iff (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (hm : le one m ∈ theory M x)
    (mem : latticeMem A d (scaleMat (natCode m) e d one) ∈ theory M x) :
    presentationFound E e d A m ∈ theory M x ↔ ∃ P Q, IdealPresentation M x E e d A m m P Q :=
  ⟨fun hit => ⟨_,_,presentation_witness ord a hm hit⟩, fun ⟨_,_,h⟩ => h.found ord a mem⟩

#print axioms presentation_witness
#print axioms IdealPresentation.found
#print axioms presentationFound_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
