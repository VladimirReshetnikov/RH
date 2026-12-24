import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealTransfer

/-! # A finite list of integral ideals covering the classes

Every accepted address is a stable full lattice with bounded index.
Every stable full lattice supplies such an address in its homothety
class. Distinct addresses can still give the same class. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matMul)
open RationalShortMultiple (shortMember)
open RationalStarAlgebraTraceForm (regRep)
open RationalCosetCode (sameLattice)
open RationalLevelResidue (addressLimit candidate toAdj fromAdj decode_spec)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A j : PTm n}

theorem ideal_entry (hit : Γ ⊢[PRAAx] idealBit E d D j ≐ one) :
    let B := candidate (shortBound d D) d j
    Γ ⊢[PRAAx] integerRect B d d ⋏ le one (weight B d) ⋏ stableLattice E B d ⋏
      le (weight B d) (classBound d D) := by
  have h := decode_spec (Γ := Γ) d (quo j (shortBound d D))
    (Common.one_le_succ (rem j (shortBound d D)))
  exact .andI h.andE₁ (.andI h.andE₂ ((idealBit_iff E d D j).iffMp hit))

theorem ideal_list (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d) :
    let R := shortFactor E d A
    let B := idealRepresentative E d D A
    let X := shortMember A d
    let i := idealAddress E d D A
    Γ ⊢[PRAAx] lt i (addressLimit (shortBound d D) d) ⋏ (idealBit E d D i ≐ one) ⋏
      neg (vecZero X d) ⋏ le one (weight R d) ⋏
      sameLattice (matMul (regRep E d X) B d d d)
        (scaleMat (natCode (weight R d)) A d d) d (toAdj R d) (fromAdj R d) := by
  ipra_rcases ideal_address field base cap ia nz hd stable as ⟨lt,ib,pb,small,live,pos,span⟩
  have h := transfer_stable field.andE₁ base ia nz hd stable ib pb (norm_nonzero field live) span
  have hit := (idealBit_iff E d D (idealAddress E d D A)).iffMpr (.andI h small)
  exact .andI lt (.andI hit (.andI live (.andI pos span)))

#print axioms ideal_entry
#print axioms ideal_list

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
