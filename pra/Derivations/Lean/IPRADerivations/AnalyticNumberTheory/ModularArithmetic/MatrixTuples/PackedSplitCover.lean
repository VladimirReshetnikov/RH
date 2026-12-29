import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitDisjoint

/-! # Coverage of every row by the finite list

Given the uniform precision bound and the projector tests at
representatives, each original matrix matches a position in the
list. The witness combines the representative index with the
frame and the two diagonal words selected on the original input. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K i j z W T : PTm n}

def splitCovered (F G B : PTm 2) (p a m L x K : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift L * pieceLimit (Syn.shift p) (Syn.shift a) (Syn.shift m)) ⋏
    splitAt F G B (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L) (Syn.shift x)
      (Syn.shift K) (var 0))

ipra_subst splitCovered [Syn.shift_subst,Syn.subst_shift,subst_pieceLimit,subst_splitAt]

theorem splitMatch.of_piece
    (fix : Γ ⊢[PRAAx] splitOwner G p a m L x j ≐ j)
    (key : Γ ⊢[PRAAx] splitKey G p a m x j ≐ traceSignature p (pieceDepth a) m m K)
    (h : let b := inst2 B j x
      Γ ⊢[PRAAx] shearPiece F p a m (fstT b) (fstT (sndT b)) z W T K) :
    Γ ⊢[PRAAx] splitMatch F G B p a m L x K j (pieceIndex z W T) := by
  refine .andI (splitMark_on z W T fix) (.andI key ?_)
  unfold splitData pieceIndex
  ipra_rw* [fst_pair,snd_pair,fix] using [subst_shearPiece,subst_inst2,subst_fstT,subst_sndT]
  exact h

theorem splitCovered.of_piece (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j L)
    (fix : Γ ⊢[PRAAx] splitOwner G p a m L x j ≐ j)
    (key : Γ ⊢[PRAAx] splitKey G p a m x j ≐ traceSignature p (pieceDepth a) m m K)
    (h : let b := inst2 B j x
      Γ ⊢[PRAAx] shearPiece F p a m (fstT b) (fstT (sndT b)) z W T K) :
    Γ ⊢[PRAAx] splitCovered F G B p a m L x K := by
  ipra_obtain ⟨low,q,r⟩ := splitAddress_read hp hj h
  unfold splitCovered
  ipra_witness (splitAddress p a m j z W T) using [subst_lt,subst_ap2,subst_pieceLimit,subst_splitAt]
  refine .andI low ?_
  dsimp only [splitAt]
  ipra_rw [q,r] using [subst_splitMatch]
  exact splitMatch.of_piece fix key h

theorem splitTable.cover (hp : Γ ⊢[PRAAx] prime p)
    (depth : Γ ⊢[PRAAx] le (splitDepth G m L x) a)
    (h : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] splitCovered F G B p a m L x (inst2 G i x) := by
  ipra_obtain ⟨hj,key,fix⟩ := splitOwner_spec G p a m x hi
  have ik := (splitTable.row h hi).andE₁
  have e := splitTable.split hp depth h hi
  have f := traceSplit.polynomial hp ik (splitTable.test h hi).andE₂.andE₂.andE₁ e
  have t := (shearPiece.of_choice hp ik f).andE₂.andE₂
  exact splitCovered.of_piece (B := B) hp hj fix key t

#print axioms splitMatch.of_piece
#print axioms splitCovered.of_piece
#print axioms splitTable.cover

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
