import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrincipalFixed

/-! # Testing both identity fibres on principal congruences

Conjugate the whole kernel of the reduction at the signature
depth. Its action fixes the opposite fixed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect subst_integralRect matMul matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A : PTm 2}
  {p a m h s v z W T j X Y b V d y Z : PTm n}

def liftedUnit (p k m X : PTm n) :=
  let q := pw p k
  let u := localPack p k m m X
  integralRect p X m m ⋏ basisChange q m u (frameInverse q m m u)

ipra_subst liftedUnit [subst_integralRect,subst_basisChange,subst_frameInverse,subst_localPack,subst_ap2]

theorem principalLevel.liftedUnit (a h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (x : Γ ⊢[PRAAx] principalLevel p (signatureDepth a m h) m X) :
    Γ ⊢[PRAAx] PackedRectangle.liftedUnit p (signatureDepth a m h) m X := by
  refine .andI x.andE₁ ?_
  ipra_rw [x.andE₂] using [subst_basisChange,subst_frameInverse]
  exact keyMatrix_basis (a := a) (h := h) hp
    (unit_lt m (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)) (keyMatrix_unit_test a m h hp)

theorem fixedAtIdentity.pushed (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (f : Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y Z)
    (x : Γ ⊢[PRAAx] principalLevel p (signatureDepth a m h) m X) :
    let k := signatureDepth a m h
    let Y := piecePush p a m z X
    Γ ⊢[PRAAx] liftedUnit p k m Y ⋏ matEq X (pieceScaled p a m z Y) m m ⋏
      matEq (matMul (inst2 A (localPack p k m m Y) y) Z d d d) Z d d := by
  ipra_obtain ⟨iy,eq,partner⟩ := pieceClass.pushPrincipal h hp c x
  have u := fixedAtIdentity.targetPartner hp c f (localPack_lt _ _ _ _ hp) partner
  exact .andI (.andI iy u.andE₁) (.andI eq u.andE₂)

theorem fixedAtIdentity.pulled (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y Z)
    (y' : Γ ⊢[PRAAx] principalLevel p (signatureDepth a m h) m Y) :
    let k := signatureDepth a m h
    let X := pieceScaled p a m z Y
    Γ ⊢[PRAAx] liftedUnit p k m X ⋏
      matEq (matMul (inst2 A (localPack p k m m X) y) Z d d d) Z d d := by
  ipra_obtain ⟨ix,partner⟩ := pieceClass.pullPrincipal h hp c y'
  have u := fixedAtIdentity.sourcePartner hp c f (localPack_lt _ _ _ _ hp) partner
  exact .andI (.andI ix u.andE₁) u.andE₂

#print axioms principalLevel.liftedUnit
#print axioms fixedAtIdentity.pushed
#print axioms fixedAtIdentity.pulled

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
