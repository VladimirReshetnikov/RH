import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalArrowRule

/-! # Reversing a finite list of matrix arrows

For each ordered pair i,j check a move below the degree of i and
a decoration below the width at i,j. The same test with i,j exchanged
supplies the return direction for the entire count matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra.ArrowRule

open_ipra
open LeanProofs.IPRA.Combinatorics.DecoratedBijection (reversal subst_reverseMove)

variable (r : ArrowRule) {n : ℕ} {Γ : List (Fm PTm n)} {h : PTm 2} {N i j x : PTm n}

def turnsFor (h : PTm 2) (i j x a : PTm n) :=
  let B := inst2 r.width zero (pairT (Syn.shift i) (pairT (Syn.shift j) (Syn.shift x)))
  let D := inst2 r.width zero (pairT (Syn.shift j) (pairT (Syn.shift i) (Syn.shift x)))
  Fm.all (lt (var 0) B ⟶ r.turn (Syn.shift i) (Syn.shift j) (Syn.shift x)
    (Syn.shift a) (var 0) (inst2 h (Syn.shift j) (Syn.shift x)) D)

def turnsAt (h : PTm 2) (i j x : PTm n) :=
  Fm.all (lt (var 0) (inst2 h (Syn.shift i) (Syn.shift x)) ⟶
    r.turnsFor h (Syn.shift i) (Syn.shift j) (Syn.shift x) (var 0))

def turnsRow (h : PTm 2) (N i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ r.turnsAt h (Syn.shift i) (var 0) (Syn.shift x))

def turns (h : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ r.turnsRow h (Syn.shift N) (var 0) (Syn.shift x))

ipra_subst turnsFor [Syn.shift_subst,Syn.subst_shift,subst_turn,subst_inst2,subst_pairT]
ipra_subst turnsAt [Syn.shift_subst,Syn.subst_shift,subst_turnsFor,subst_inst2]
ipra_subst turnsRow [Syn.shift_subst,Syn.subst_shift,subst_turnsAt]
ipra_subst turns [Syn.shift_subst,Syn.subst_shift,subst_turnsRow]

theorem flipsAt_of_turns (t : Γ ⊢[PRAAx] r.turnsAt h i j x) :
    Γ ⊢[PRAAx] ArrowList.flipsAt r.side h i j x := by
  dsimp only [ArrowList.flipsAt,reversal]
  ipra_enter [ha] using [subst_reverseMove,subst_inst2,subst_pairT]
  refine r.reverse_move (.eqRefl _) (.eqRefl _) ?_
  have v := t.allOpen.wk.impE ha
  dsimp only [turnsFor] at v
  simpa only [side,Syn.shift,subst_inst2,subst_pairT,LeanProofs.ConciseIPRA.PTm.subst_zero] using v

theorem flips_of_turns (t : Γ ⊢[PRAAx] r.turns h N x) :
    Γ ⊢[PRAAx] ArrowList.flips r.side h N x := by
  unfold ArrowList.flips ArrowList.flipsRow
  ipra_enter [hi,hj] with [t] using [subst_turns,ArrowList.subst_flipsAt]
  refine r.flipsAt_of_turns ?_
  ipra_elim t at (var 1) with [hi] using [turns,subst_turnsRow]
    at (var 0) with [hj] using [turnsRow,subst_turnsAt]

theorem reversals_of_turns (t : Γ ⊢[PRAAx] r.turns h N x) :
    Γ ⊢[PRAAx] decoratedReversal (ArrowList.count r.side) ArrowList.index h ArrowList.index
      (ArrowList.bound r.side) r.side N x x :=
  ArrowList.reversals r.side (r.flips_of_turns t)

#print axioms flipsAt_of_turns
#print axioms flips_of_turns
#print axioms reversals_of_turns

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra.ArrowRule
