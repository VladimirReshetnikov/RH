import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugateLifts

/-! # Conjugate lifts of codes in the identity fibres

The two index maps agree at the identity code. Thus membership in
either identity fibre is witnessed by an exact pair of integral lifts
with the opposite code fixed to the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T j X Y h : PTm n}

def pieceLifts (p a k m z X Y : PTm n) :=
  let c := a+one
  let b := shearCandidateWidth p a c m z
  conjugateLifts p a k (shearCandidateB p a c m z) (shearCandidateC p a c m z)
    (shearCandidateD p a c m z) (shearCandidateU p a c m z) m b (monus m b) X Y

ipra_subst pieceLifts [subst_conjugateLifts,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]

theorem pieceClass.paired_iff (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h)) (hy : Γ ⊢[PRAAx] lt Y (keyCount p a m h)) :
    let k := signatureDepth a m h
    Γ ⊢[PRAAx] Fm.iff (pieceSource p a k m z (keyMatrix p a m h X) ≐
      pieceTarget p a k m z (keyMatrix p a m h Y)) (pieceLifts p a k m z X Y) :=
  frameKeys_iff_conjugateLifts a hp c.andE₂.andE₂.andE₂.andE₁.andE₁ hx hy

theorem pieceClass.sourceIdentity_iff (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h)) :
    let k := signatureDepth a m h
    let I := unit (pw p k) m
    Γ ⊢[PRAAx] Fm.iff (pieceSource p a k m z (keyMatrix p a m h X) ≐
      pieceSource p a k m z (keyMatrix p a m h I)) (pieceLifts p a k m z X I) := by
  have same := pieceClass.sameUnitIndex h hp c
  have hi := unit_lt m (pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a m h))
  have pair := pieceClass.paired_iff hp c hx hi
  refine .andI ?_ ?_ <;> ipra_enter [e] with [same,pair]
  · exact pair.iffMp (e.eqTrans same)
  exact (pair.iffMpr e).eqTrans same.eqSymm

theorem pieceClass.targetIdentity_iff (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hy : Γ ⊢[PRAAx] lt Y (keyCount p a m h)) :
    let k := signatureDepth a m h
    let I := unit (pw p k) m
    Γ ⊢[PRAAx] Fm.iff (pieceTarget p a k m z (keyMatrix p a m h Y) ≐
      pieceTarget p a k m z (keyMatrix p a m h I)) (pieceLifts p a k m z I Y) := by
  have same := pieceClass.sameUnitIndex h hp c
  have hi := unit_lt m (pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a m h))
  have pair := pieceClass.paired_iff (h := h) hp c hi hy
  refine .andI ?_ ?_ <;> ipra_enter [e] with [same,pair]
  · exact pair.iffMp (same.eqTrans e.eqSymm)
  exact (pair.iffMpr e).eqSymm.eqTrans same

#print axioms pieceClass.paired_iff
#print axioms pieceClass.sourceIdentity_iff
#print axioms pieceClass.targetIdentity_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
