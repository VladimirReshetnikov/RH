import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeySelection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPiecePush

/-! # Finite partners for both cell tests

A selected matrix has a partner among the high precision lifts on
the opposite side. The construction first changes the frame exactly
and then reduces and lifts again. Only the common index is retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect matEq_refl matEq_symm isEq eq_of_isEq_one)
open RationalMatrixHorner (coefficientsIntegral)
open RationalMatrixValuation (modAt)
open RationalSlicedFrame (frameScale_integral frameScale_clear_integral inScaledFrame_fromScaledFrame)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m z d y W T j X Y : PTm n}

theorem rationalLift_localPack_at (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] modAt p k (rationalLift (pw p k) m m (localPack p k m m X)) X m m :=
  modAt_of_localPack_eq hp (integral_rationalLift _ _ _ _ hp) ix
    (localPack_rationalLift_self hp (localPack_lt _ _ _ _ hp))

theorem pieceClass.targetPartner (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (hit : Γ ⊢[PRAAx] isEq (localPack p (a+pieceDepth a) m m X) j ≐ one) :
    let u := localPack p k m m (piecePush p a m z X)
    Γ ⊢[PRAAx] lt u (size (pw p k) m m) ⋏
      pieceSource p a k m z X ≐ pieceTarget p a k m z (rationalLift (pw p k) m m u) := by
  intro u
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  have iy := (pieceClass.push hp hf c ix (eq_of_isEq_one hit)).andE₁.andE₂.andE₂.andE₂.andE₁
  have inv := inScaledFrame_fromScaledFrame a X hp f
  have index := frameKeys_eq k hp f ix iy (matEq_symm inv)
  have lift := reverseKey_congr hp (frameScale_integral a hp f) (frameScale_clear_integral a hp f)
    (integral_rationalLift (pw p k) m m u hp) iy (rationalLift_localPack_at k hp iy)
  exact .andI (localPack_lt _ _ _ _ hp) (index.eqTrans lift.eqSymm)

theorem pieceClass.sourcePartner (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (hit : Γ ⊢[PRAAx] cellSelection p a m z j Y ≐ one) :
    let u := localPack p k m m (pieceScaled p a m z Y)
    Γ ⊢[PRAAx] lt u (size (pw p k) m m) ⋏
      pieceSource p a k m z (rationalLift (pw p k) m m u) ≐ pieceTarget p a k m z Y := by
  intro u
  have f := c.andE₂.andE₂.andE₂.andE₁.andE₁
  have ix := ((cellSelection_iff p a m z j Y).iffMp hit).andE₁
  have index := frameKeys_eq (a := a) k hp f ix iy (matEq_refl _ _ _)
  have lift := forwardKey_congr hp (frameScale_integral a hp f) (frameScale_clear_integral a hp f)
    (integral_rationalLift (pw p k) m m u hp) ix (rationalLift_localPack_at k hp ix)
  exact .andI (localPack_lt _ _ _ _ hp) (lift.eqTrans index)

#print axioms rationalLift_localPack_at
#print axioms pieceClass.targetPartner
#print axioms pieceClass.sourcePartner

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
