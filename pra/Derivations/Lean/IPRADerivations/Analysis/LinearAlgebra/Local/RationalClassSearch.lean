import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDecodedLattice

/-! # A bounded list covering the homothety classes

One address specifies a congruence kernel. For the address obtained
from the short member, multiplying this lattice by that member
gives the original lattice scaled by a positive integer. The list
may contain repetitions and lattices that are not ideals. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalShortMultiple (shortMember)
open RationalStarAlgebraTraceForm (regRep)
open RationalCosetCode (sameLattice sameLattice_image sameLattice_right)
open RationalLevelResidue (address addressLimit candidate address_lt decoded_lattice toAdj fromAdj)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A R : PTm n}

theorem class_address (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ir : Γ ⊢[PRAAx] integerRect R d d)
    (eq : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d (shortMember A d)) d d) :
    let C := shortBound d D
    let j := address C d R
    let B := candidate C d j
    let X := shortMember A d
    Γ ⊢[PRAAx] lt j (addressLimit C d) ⋏ integerRect B d d ⋏
      le one (weight B d) ⋏ le (weight B d) (classBound d D) ⋏
      neg (vecZero X d) ⋏ le one (weight R d) ⋏
      sameLattice (matMul (regRep E d X) B d d d)
        (scaleMat (natCode (weight R d)) A d d) d (toAdj R d) (fromAdj R d) := by
  ipra_rcases class_reduction field base cap ia nz hd ir eq as ⟨live,pos,small,_,_,_,scale⟩
  ipra_rcases decoded_lattice ir pos hd small as ⟨ib,pb,size,span⟩
  have bound := le_congr size.eqSymm (.eqRefl _) (pw_le_pw (pred d) small)
  have change := sameLattice_right (sameLattice_image (regRep E d (shortMember A d)) span) scale
  exact .andI (address_lt pos small) (.andI ib (.andI pb (.andI bound (.andI live
    (.andI pos change)))))

#print axioms class_address

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
