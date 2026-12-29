import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceConjugacy

/-! # Pushing a whole selected residue class into a shear piece

An integral matrix with the selected code can replace its
canonical lift. Returning to the original frame preserves all
power traces, and the piece test certifies integrality there. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (sameTraces sameTraces_intertwine)
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)
open RationalSlicedFrame (fromScaledFrame subst_fromScaledFrame inScaledFrame_fromScaledFrame
  frameScale frameScale_inverse)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T j X : PTm n}

def piecePush (p a m z X : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  fromScaledFrame p a (shearCandidateB p a k m z) (shearCandidateC p a k m z)
    (shearCandidateD p a k m z) (shearCandidateU p a k m z) m b (monus m b) X

ipra_subst piecePush [subst_fromScaledFrame,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]

theorem pieceClass.push (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hit : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m X ≐ j) :
    let K := piecePush p a m z X
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T K ⋏ pieceCode p a m z K ≐ j ⋏
      sameTraces K X m := by
  intro K
  have f := hit.andE₂.andE₂.andE₂.andE₁.andE₁
  have eq := inScaledFrame_fromScaledFrame a X hp f
  have ii := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) eq ix
  have e : Γ ⊢[PRAAx] pieceCode p a m z K ≐ j :=
    (localPack_congr (a+pieceDepth a) hp ii ix eq).eqTrans code
  have bit : Γ ⊢[PRAAx] pieceBit F p a m d y z W T (pieceCode p a m z K) ≐ one := by
    ipra_rw [e] using [subst_pieceBit]
    exact (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMpr hit
  refine .andI (shearPiece_of_normalized hp hf (wellFormedRect_matMul _ _ _ _ _) ii bit) (.andI e ?_)
  ipra_obtain ⟨pr,rp⟩ := frameScale_inverse a hp f
  exact sameTraces_intertwine (matMul_replace_right _ m (matMul_inverse_pair_right X m rp)) pr rp

#print axioms pieceClass.push

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
