import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingClassSizes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRankBound

/-! # Class tuples for the two frames of the ordinary lift

Tags are zero-based. The selected frame has positive rank, so the
successor of the tag recovers its rank exactly. The same cutoff and
comparison procedure serve either frame and their direct sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (TransportLevel codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderAdmissibleRanks (nearRank auxiliary_rank_prime)
open TerminalLiftKernel.Program (classes)
open TerminalLiftTuple (small count)
open TerminalNullChoice.Stage (liftRank rowRank frame_ranks subst_liftRank subst_rowRank)

inductive Frame
  | lift | row | both

variable {n : ℕ} {Γ : List (Fm PTm n)}

def Frame.size (f : Frame) (W j : PTm n) :=
  match f with
  | .lift => liftRank W j
  | .row => rowRank W j
  | .both => liftRank W j + rowRank W j

def Frame.tag (f : Frame) (W : PTm 1) : PTm 2 :=
  pred (f.size (inst1 W (var 1)) (var 0))

theorem Frame.tag_at (f : Frame) (W : PTm 1) (j z : PTm n) :
    inst2 (f.tag W) j z = pred (f.size (inst1 W z) j) := by
  change Syn.subst ![j,z] (f.tag W) = _
  cases f <;> simp only [tag,size,PTm.subst_pred,PTm.subst_add,subst_liftRank,subst_rowRank,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem Frame.bounds (f : Frame) (W j : PTm n) (hw : Γ ⊢[PRAAx] le (num 40) W)
    (hj : Γ ⊢[PRAAx] le j (nearRank W)) :
    Γ ⊢[PRAAx] le one (f.size W j) ⋏ le (f.size W j) (pw W (num 7)) := by
  ipra_rcases frame_ranks W j hw hj as ⟨a,b,c⟩
  have u : Γ ⊢[PRAAx] le one (liftRank W j) :=
    le_trans (SpreadBesselScale.ranks W (le_trans (by ipra_le!) hw)).andE₂.andE₁
      (le_add_right _ _)
  cases f with
  | lift => exact .andI u a
  | row =>
    have r := (auxiliary_rank_prime W (le_trans (by ipra_le!) hw)).andE₁
    exact .andI (le_trans (le_trans Common.one_le_two r) (le_add_right _ _)) b
  | both => exact .andI (le_trans u (le_add_right _ _)) c

theorem Frame.rank_at {Δ : List (Fm PTm 1)} (f : Frame) (X y j : PTm 1)
    (hw : Δ ⊢[PRAAx] le (num 40) (inst1 X y))
    (hj : Δ ⊢[PRAAx] le j (nearRank (inst1 X y))) :
    let t := inst2 (f.tag (inst1 X y)) j (var 0)
    Δ ⊢[PRAAx] lt t (inst1 (rankCount X) y) ⋏
      inst1 rankValue (pairT t y) ≐ f.size (inst1 X y) j := by
  intro t
  have p := f.bounds _ j hw hj
  have e : Δ ⊢[PRAAx] succ t ≐ f.size (inst1 X y) j := by
    unfold t
    rw [tag_at,inst1_var]
    exact (Common.pos_of_one_le p.andE₁).eqSymm
  rw [rankValue_at]
  refine .andI ?_ ((congrSucc (fst_pair t y)).eqTrans e)
  simpa only [lt,inst1,rankCount,pw,subst_ap2,PTm.subst_num] using
    le_congr e.eqSymm (.eqRefl _) p.andE₂

theorem FamilyBounds.frame_tuples_of_occupied {M : PRAModel} {x : M.V} {F : TransportLevel}
    {d X c y b : PTm 1}
    (h : FamilyBounds M x F d (rankInput X) rankValue c (inst1 (rankCount X) y) y)
    (occupied : FirstCover.Occupied M x
      (movingRelation F codeRows codeIndex d (rankInput X) rankValue c) (inst1 (rankCount X) y) b y)
    (hw : le (num 40) (inst1 X y) ∈ theory M x) (f : Frame) :
    let W := inst1 X y
    let m := nearRank W
    let R := movingRelation F codeRows codeIndex d (rankInput X) rankValue c
    let r := FirstCover.radix R (f.tag W) b y
    small r (var 0) m (classes W) ∈ theory M x ∧ le one (count r (var 0) m) ∈ theory M x ∧
      le (count r (var 0) m) (pw (classes W) m) ∈ theory M x := by
  refine h.tuples_of_occupied occupied (f.tag (inst1 X y)) ?_
  intro j hj
  ipra_derive [hw,hj]
  exact (f.rank_at X y j hw (le_of_lt hj)).andE₁

theorem FamilyBounds.frame_tuples {M : PRAModel} {x : M.V} {F : TransportLevel}
    {d X c y b : PTm 1}
    (h : FamilyBounds M x F d (rankInput X) rankValue c (inst1 (rankCount X) y) y)
    (complete : FirstCover.Simultaneous M x
      (movingRelation F codeRows codeIndex d (rankInput X) rankValue c) (inst1 (rankCount X) y) b y)
    (hw : le (num 40) (inst1 X y) ∈ theory M x) (f : Frame) :
    let W := inst1 X y
    let m := nearRank W
    let R := movingRelation F codeRows codeIndex d (rankInput X) rankValue c
    let r := FirstCover.radix R (f.tag W) b y
    small r (var 0) m (classes W) ∈ theory M x ∧ le one (count r (var 0) m) ∈ theory M x ∧
      le (count r (var 0) m) (pw (classes W) m) ∈ theory M x :=
  h.frame_tuples_of_occupied (h.occupied_of_complete complete) hw f

#print axioms Frame.tag_at
#print axioms Frame.bounds
#print axioms Frame.rank_at
#print axioms FamilyBounds.frame_tuples_of_occupied
#print axioms FamilyBounds.frame_tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
