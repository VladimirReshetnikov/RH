import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceRecovery
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitDisjoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignature

/-! # The finite tests at a record recover its original piece

Require the input to preserve the scaled lattice. All remaining
tests use the row and its finite code. For integral inputs these
conditions are equivalent to matching the row on the original
matrix, including its signature. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect wellFormedRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K i w : PTm n}

def splitPass (F G B : PTm 2) (p a m L x K i w : PTm n) :=
  let z := fstT w
  let j := pieceCode p a m z K
  let b := splitData G B p a m L x i
  splitMark G p a m L x i w ≐ one ⋏ integralRect p (pieceScaled p a m z K) m m ⋏
    pieceBit F p a m (fstT b) (fstT (sndT b)) z (fstT (sndT w)) (sndT (sndT w)) j ≐ one ⋏
    liftedSignature p (a+pieceDepth a) (pieceDepth a) m m j ≐ splitKey G p a m x i

ipra_subst splitPass [subst_splitMark,subst_integralRect,subst_pieceScaled,subst_pieceBit,subst_pieceCode,
  subst_splitData,subst_liftedSignature,subst_pieceDepth,subst_splitKey,subst_fstT,subst_sndT]

theorem splitMatch.pass (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (h : Γ ⊢[PRAAx] splitMatch F G B p a m L x K i w) :
    Γ ⊢[PRAAx] splitPass F G B p a m L x K i w := by
  ipra_obtain ⟨mark,key,piece⟩ := h
  have hf := (splitTable.test tab hi).andE₂.andE₂.andE₁
  exact ipra_and [mark,shearPiece.scaled hp piece,(shearPiece.selected hp hf piece).andE₁,
    (shearPiece.signature m hp hf piece).eqTrans key.eqSymm]

theorem splitPass.matched (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (h : Γ ⊢[PRAAx] splitPass F G B p a m L x K i w) :
    Γ ⊢[PRAAx] splitMatch F G B p a m L x K i w := by
  ipra_obtain ⟨mark,scaled,hit,key⟩ := h
  have hf := (splitTable.test tab hi).andE₂.andE₂.andE₁
  have piece := shearPiece_of_bit hp hf ik scaled hit
  exact ipra_and [mark,key.eqSymm.eqTrans (shearPiece.signature m hp hf piece),piece]

theorem splitPass.integral (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (wf : Γ ⊢[PRAAx] wellFormedRect K m m)
    (h : Γ ⊢[PRAAx] splitPass F G B p a m L x K i w) :
    Γ ⊢[PRAAx] integralRect p K m m :=
  (shearPiece_of_normalized hp (splitTable.test tab hi).andE₂.andE₂.andE₁ wf
    h.andE₂.andE₁ h.andE₂.andE₂.andE₁).andE₂.andE₂.andE₂.andE₁

theorem splitPass_iff (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (w : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (splitPass F G B p a m L x K i w) (splitMatch F G B p a m L x K i w) :=
  .andI (.impI (splitPass.matched hp.wk tab.wk hi.wk ik.wk .hyp0))
    (.impI (splitMatch.pass hp.wk tab.wk hi.wk .hyp0))

#print axioms splitMatch.pass
#print axioms splitPass.matched
#print axioms splitPass.integral
#print axioms splitPass_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
