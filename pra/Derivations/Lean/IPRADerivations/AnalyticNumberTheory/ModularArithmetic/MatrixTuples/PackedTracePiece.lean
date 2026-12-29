import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement

/-! # A trace split reaches a mask at the stored precision

Check the projector equation on the original integral matrix.
After the frame and diagonal blocks have been chosen, the shorter
code still passes the piece test and gives the original residue.
The decoded sample need only agree to the working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1490000
set_option maxRecDepth 27200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (coefficientsIntegral scalarHorner)
open RationalMatrixValuation (modAt lowerAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y K z W T : PTm n}

theorem shearPiece.selected (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    let j := pieceCode p a m z K
    Γ ⊢[PRAAx] pieceBit F p a m d y z W T j ≐ one ⋏
      pieceResidue p a m z j ≐ localPack p one m m K ⋏
      modAt p (pieceDepth a) K (pieceSample p a m z j) m m := by
  have e := shearPiece.class_of_code hp hf h (.eqRefl _)
  have ik := h.andE₂.andE₂.andE₂.andE₁
  have ib := e.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have r := localPack_eq_of_modAt hp ik ib (lowerAt (pieceDepth_pos a) e.andE₂)
  exact ipra_and [(pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMpr e.andE₁,r.eqSymm,e.andE₂]

theorem traceSplit.piece (hp : Γ ⊢[PRAAx] prime p) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] traceSplit p a m (scalarHorner F K m d y (succ d))) :
    let k := a+one
    let z := polynomialChoice F p a m d y K
    let b := shearCandidateWidth p a k m z
    let r := monus m b
    let W := packedBlock p k (shearCandidateC p a k m z) (shearCandidateB p a k m z) K m b b
    let T := packedBlock p k (shearCandidateU p a k m z) (shearCandidateD p a k m z) K m r r
    let j := pieceCode p a m z K
    Γ ⊢[PRAAx] le one b ⋏ lt b m ⋏ shearPiece F p a m d y z W T K ⋏
      pieceBit F p a m d y z W T j ≐ one ⋏ pieceResidue p a m z j ≐ localPack p one m m K ⋏
      modAt p (pieceDepth a) K (pieceSample p a m z j) m m := by
  ipra_obtain ⟨lo,hi,t⟩ := shearPiece.of_choice hp ik (traceSplit.polynomial hp ik hf h)
  exact ipra_and [lo,hi,t,shearPiece.selected hp hf t]

#print axioms shearPiece.selected
#print axioms traceSplit.piece

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
