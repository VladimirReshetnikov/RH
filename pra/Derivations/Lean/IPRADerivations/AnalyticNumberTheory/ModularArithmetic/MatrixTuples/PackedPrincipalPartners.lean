import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityLifts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPiecePush
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalUnits
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalConjugation

/-! # Images of the principal congruence subgroups

Every integral lift of the identity can be moved in either direction.
The transported matrix is integral, and its code pairs with the
identity at the original signature depth. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p k a m s v z W T j X Y : PTm n}

def principalLevel (p k m X : PTm n) :=
  integralRect p X m m ⋏ localPack p k m m X ≐ unit (pw p k) m

ipra_subst principalLevel [subst_integralRect,subst_localPack,subst_unit,subst_ap2]

theorem principalLevel.atIdentity (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (u : Γ ⊢[PRAAx] principalLevel p k m X) :
    Γ ⊢[PRAAx] modAt p k X (identityMat m) m m :=
  modAt_of_localPack_eq hp u.andE₁ (integralRect_identityMat p m hp)
    (u.andE₂.eqTrans (localPack_identity m hp hk).eqSymm)

theorem pieceClass.pushPrincipal (h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (x : Γ ⊢[PRAAx] principalLevel p (signatureDepth a m h) m X) :
    let k := signatureDepth a m h
    let Y := piecePush p a m z X
    Γ ⊢[PRAAx] integralRect p Y m m ⋏ matEq X (pieceScaled p a m z Y) m m ⋏
      pieceLifts p a k m z (unit (pw p k) m) (localPack p k m m Y) := by
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  have near := principalLevel.atIdentity hp (signatureDepth_pos a m h) x
  have iy := (frameScale_push_principal hp f (signatureDepth_piece a m h) near).andE₁
  have eq := matEq_symm (inScaledFrame_fromScaledFrame a X hp f)
  refine .andI iy (.andI eq ?_)
  exact conjugateLifts.of_pair (L := X) (K := piecePush p a m z X)
    (ipra_and [x.andE₁,iy,x.andE₂,.eqRefl _,eq])

theorem pieceClass.pullPrincipal (h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (y : Γ ⊢[PRAAx] principalLevel p (signatureDepth a m h) m Y) :
    let k := signatureDepth a m h
    let X := pieceScaled p a m z Y
    Γ ⊢[PRAAx] integralRect p X m m ⋏
      pieceLifts p a k m z (localPack p k m m X) (unit (pw p k) m) := by
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  have near := principalLevel.atIdentity hp (signatureDepth_pos a m h) y
  have ix := (frameScale_pull_principal hp f (signatureDepth_piece a m h) near).andE₁
  refine .andI ix ?_
  exact conjugateLifts.of_pair (L := pieceScaled p a m z Y) (K := Y)
    (ipra_and [ix,y.andE₁,.eqRefl _,y.andE₂,matEq_refl _ _ _])

#print axioms principalLevel.atIdentity
#print axioms pieceClass.pushPrincipal
#print axioms pieceClass.pullPrincipal

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
