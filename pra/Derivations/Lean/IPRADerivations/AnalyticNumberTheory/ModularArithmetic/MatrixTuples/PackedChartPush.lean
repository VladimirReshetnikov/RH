import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPiecePush
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitPullback

/-! # The whole scaled cell passes the original split test

Push an arbitrary integral lift of the selected code back to the
original basis. It belongs to the required chart and reduces to
the prescribed coarse residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 25600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (sameTraces)
open RationalMatrixAlgebra
open RationalSlicedFrame (inScaledFrame_fromScaledFrame fromScaledFrame_inScaledFrame)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x X i w j Y : PTm n}

theorem chartHit.push (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i w j)
    (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m Y ≐ j) :
    let K := piecePush p a m (fstT w) Y
    Γ ⊢[PRAAx] integralRect p K m m ⋏ matEq (pieceScaled p a m (fstT w) K) Y m m ⋏
      splitBit F G B p a m L x K i w ≐ one ⋏ localPack p one m m K ≐ X ⋏ sameTraces K Y m := by
  intro K
  have bit := hit.andE₂.andE₂.andE₂.andE₁
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp bit
  ipra_obtain ⟨piece,e,tr⟩ := pieceClass.push hp (splitIntegrals.atIndex tab hi) c iy code
  have test : Γ ⊢[PRAAx] chartHit F G B p a m L x X i w (pieceCode p a m (fstT w) K) := by
    ipra_rw [e] using [subst_chartHit]
    exact hit
  have wk : Γ ⊢[PRAAx] wellFormedRect K m m := wellFormedRect_matMul _ _ _ _ _
  have ok := (chartHit_iff hp tab hi wk X w).iffMp (.andI (shearPiece.scaled hp piece) test)
  have inv := inScaledFrame_fromScaledFrame a Y hp c.andE₂.andE₂.andE₂.andE₁.andE₁
  exact ipra_and [piece.andE₂.andE₂.andE₂.andE₁,inv,ok.andE₁,ok.andE₂,tr]

theorem chartHit.roundTrip (K : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i w j) :
    Γ ⊢[PRAAx] matEq (piecePush p a m (fstT w) (pieceScaled p a m (fstT w) K)) K m m := by
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  exact fromScaledFrame_inScaledFrame a K hp c.andE₂.andE₂.andE₂.andE₁.andE₁

#print axioms chartHit.push
#print axioms chartHit.roundTrip

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
