import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentationTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProductResidueTest

/-! # Three equality tests for a presentation at a common modulus -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalIntegralBlocks (integerRect)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCosetCode (code subst_code columnsBit subst_columnsBit)
open RationalLatticeBox (rectKey subst_rectKey)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalMatrixScaling (subst_scaleMat)
open RationalSignedInteger (subst_natCode)
open RationalStarAlgebraTraceForm (subst_algMul)

def presentationTrial {n : ℕ} (E e d A m X Y : PTm n) :=
  (code A d X ≐ code A d (zeroMat d one)) ⋏
    (columnsBit (idealKernel E (identityMat d) d Y m) A d d ≐ one) ⋏
    (rectKey (algMul E d X Y) d one (m*m) ≐ rectKey (scaleMat (natCode m) e d one) d one (m*m))

ipra_subst presentationTrial [subst_code,subst_zeroMat,subst_columnsBit,subst_idealKernel,
  subst_identityMat,subst_rectKey,subst_algMul,subst_scaleMat,subst_natCode]

ipra_bounded presentationTrial (E e d A m X Y) as presentationSyntax presentation_formula

variable {M : PRAModel} {x : M.V} {E e d D A m X Y : PTm 1}

theorem presentationTrial_iff (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (hm : le one m ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x) :
    presentationTrial E e d A m X Y ∈ theory M x ↔ IdealPresentation M x E e d A m m X Y := by
  unfold presentationTrial
  rw [mem_and_iff,mem_and_iff,presentation_test_iff ord a hm iy]
  constructor
  · rintro ⟨mx,test,eq⟩
    have t := ipra_fact [ord,hm,ix,iy,eq] => product_residue_test ord hm ix iy eq
    exact ⟨hm,⟨_,_,t⟩,mx,test⟩
  intro h
  obtain ⟨_,_,r⟩ := h.residue
  exact ⟨h.member,h.test,ipra_fact [ord,hm,r] => product_residue_key ord hm r⟩

#print axioms subst_presentationTrial
#print axioms presentation_formula

#print axioms presentationTrial_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
