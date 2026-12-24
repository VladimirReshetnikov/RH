import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassSearch

/-! # A bounded address for every stable lattice

Evaluate the integral factor at the short member itself. The
address, the decoded basis and both changes of generators are
terms in the input data. No factorization is supplied as input. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalShortMultiple (shortMember short_member)
open RationalStarAlgebraTraceForm (regRep)
open RationalCosetCode (sameLattice)
open RationalLevelResidue (address addressLimit candidate toAdj fromAdj)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalOrthogonalBasis (vecZero)
open RationalShortMultiple (subst_shortMember)
open RationalLevelResidue (subst_address subst_candidate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A : PTm n}

def shortFactor (E d A : PTm n) := idealCoordinates E A d (shortMember A d)
def idealAddress (E d D A : PTm n) := address (shortBound d D) d (shortFactor E d A)
def idealRepresentative (E d D A : PTm n) := candidate (shortBound d D) d (idealAddress E d D A)

ipra_subst shortFactor [subst_idealCoordinates,subst_shortMember]
ipra_subst idealAddress [subst_address,subst_shortBound,subst_shortFactor]
ipra_subst idealRepresentative [subst_candidate,subst_shortBound,subst_idealAddress]

theorem short_factor (comm : Γ ⊢[PRAAx] RationalStarAlgebraTraceForm.isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d) :
    let R := shortFactor E d A
    Γ ⊢[PRAAx] integerRect R d d ⋏
      matEq (matMul A R d d d) (regRep E d (shortMember A d)) d d := by
  have h := short_member ia nz hd
  exact ideal_factor comm base ia nz hd stable h.andE₁ h.andE₂.andE₂.andE₁

theorem ideal_address (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d) :
    let R := shortFactor E d A
    let B := idealRepresentative E d D A
    let X := shortMember A d
    Γ ⊢[PRAAx] lt (idealAddress E d D A) (addressLimit (shortBound d D) d) ⋏
      integerRect B d d ⋏ le one (weight B d) ⋏ le (weight B d) (classBound d D) ⋏
      neg (vecZero X d) ⋏ le one (weight R d) ⋏
      sameLattice (matMul (regRep E d X) B d d d)
        (scaleMat (natCode (weight R d)) A d d) d (toAdj R d) (fromAdj R d) := by
  have f := short_factor field.andE₁ base ia nz hd stable
  exact class_address field base cap ia nz hd f.andE₁ f.andE₂

#print axioms subst_shortFactor
#print axioms subst_idealAddress
#print axioms subst_idealRepresentative
#print axioms short_factor
#print axioms ideal_address

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
