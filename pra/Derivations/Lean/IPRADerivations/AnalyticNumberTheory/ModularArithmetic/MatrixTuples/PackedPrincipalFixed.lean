import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrincipalPartners
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityFixed

/-! # Action of an identity partner on the fixed space

The residue opposite a principal lift is invertible and acts
trivially on the corresponding fixed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (matMul matEq)
open LeanProofs.IPRA.Analysis.RationalMatrixFamilies (selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A : PTm 2}
  {p a m h s v z W T j X b V d y Z : PTm n}

theorem fixedAtIdentity.sourcePartner (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y Z)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (u : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceLifts p a k m z X (unit (pw p k) m)) :
    let q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X) ⋏
      matEq (matMul (inst2 A X y) Z d d d) Z d d := by
  have same := (pieceClass.sourceIdentity_iff hp c hx).iffMpr u
  have link := same.eqTrans (pieceClass.sameUnitIndex h hp c)
  refine .andI (pieceClass.sourceUnit hp c hx link) (selectedFixed.atIndex f hx ?_)
  ipra_rw [sourceTag_at,sourceTag_at]
  exact same

theorem fixedAtIdentity.targetPartner (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (f : Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y Z)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (u : let k := signatureDepth a m h
      Γ ⊢[PRAAx] pieceLifts p a k m z (unit (pw p k) m) X) :
    let q := pw p (signatureDepth a m h)
    Γ ⊢[PRAAx] basisChange q m X (frameInverse q m m X) ⋏
      matEq (matMul (inst2 A X y) Z d d d) Z d d := by
  have same := (pieceClass.targetIdentity_iff hp c hx).iffMpr u
  have link := (pieceClass.sameUnitIndex h hp c).eqTrans same.eqSymm
  refine .andI (pieceClass.targetUnit hp c hx link) (selectedFixed.atIndex f hx ?_)
  ipra_rw [targetTag_at,targetTag_at]
  exact same

#print axioms fixedAtIdentity.sourcePartner
#print axioms fixedAtIdentity.targetPartner

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
