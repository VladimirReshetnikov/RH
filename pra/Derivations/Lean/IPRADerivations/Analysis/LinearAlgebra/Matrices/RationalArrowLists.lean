import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDecoratedReversal
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Core.OrderTactics

/-! # Counting retained arrows directly from a reversal rule

Both the start reader and the move reader pair their index with
the parameter. At target j the resulting row counts the retained
decorations of the current move. A nonzero count supplies an
actual decoration by selecting rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 23200

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra.ArrowList

open_ipra


open LeanProofs.IPRA.Combinatorics.DecoratedBijection
open LeanProofs.IPRA.Combinatorics.FiniteBijection (inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)
open LeanProofs.IPRA.Signum (sg)

variable (s : Side) {n : ℕ} {Γ : List (Fm PTm n)} {h : PTm 2} {i j a r x : PTm n}

def index : PTm 2 := pairT (var 0) (var 1)
def bound : PTm 2 := inst2 s.width zero index

def count : PTm 2 :=
  let a := fstT (var 1)
  let ix := sndT (var 1)
  let z := pairT (fstT ix) (pairT (var 0) (sndT ix))
  let B := inst2 s.width zero z
  ap2 (sumF (offB (sg s.keep))) B (pairT (a*B) z)

def first (i j a x : PTm n) :=
  let z := pairT i (pairT j x)
  let B := inst2 s.width zero z
  sel (offB s.keep) zero B (pairT (a*B) z)

ipra_subst first [subst_sel,subst_inst2,subst_pairT]

theorem index_at (i x : PTm n) : Γ ⊢[PRAAx] inst2 index i x ≐ pairT i x := by
  ipra_eval! [index,subst_pairT]

theorem bound_at (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (bound s) i (pairT j x) ≐ inst2 s.width zero (pairT i (pairT j x)) := by
  ipra_eval! [bound,index,subst_inst2,subst_pairT]

theorem count_at (i j a x : PTm n) :
    let z := pairT i (pairT j x)
    let B := inst2 s.width zero z
    Γ ⊢[PRAAx] inst2 (count s) j (inst2 index a (inst2 index i x)) ≐
      ap2 (sumF (offB (sg s.keep))) B (pairT (a*B) z) := by
  dsimp only
  ipra_rw [index_at i x,index_at a _] using [subst_inst2]
  ipra_eval! [count,subst_inst2,subst_ap2,subst_pairT]

private theorem rank_eq (B a z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (sg s.keep))) B (pairT (a*B) z) ≐
      rank (offB s.keep) B (pairT (a*B) z) := by
  apply sum_congr_bounded
  ipra_enter [_hk] using [subst_pairT]
  refine (inst2_offB_pair (sg s.keep) _ _ _).eqTrans ?_
  rw [inst2_sgB,Foundations.BoundedReflection.inst2_sgB]
  exact Common.congrSg (inst2_offB_pair s.keep _ _ _).eqSymm

theorem first_spec (nz : Γ ⊢[PRAAx] neg (inst2 (count s) j (inst2 index a (inst2 index i x)) ≐ zero)) :
    let z := pairT i (pairT j x)
    let B := inst2 s.width zero z
    let k := first s i j a x
    Γ ⊢[PRAAx] lt k B ⋏ sg (inst2 s.keep (a*B+k) z) ≐ one := by
  intro z B k
  have eq := (count_at (Γ := Γ) s i j a x).eqTrans (rank_eq s B a z)
  have h := sel_spec (offB s.keep) (lt_congr (.eqRefl zero) eq (OrderTactics.one_le_of_ne_zero nz))
  refine .andI h.andE₁ ?_
  exact Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero
    (.impI (h.andE₂.andE₁.wk.impE ((inst2_offB_pair s.keep k (a*B) z).eqTrans .hyp0))))

theorem column (H i j x : PTm n) :
    let z := pairT i (pairT j x)
    Γ ⊢[PRAAx] decoratedColumn (count s) index s.keep H (inst2 (bound s) i (pairT j x)) j
      (inst2 index i x) z := by
  dsimp only
  ipra_rw [bound_at s i j x] using [subst_decoratedColumn]
  unfold decoratedColumn
  ipra_enter [_ha] using [subst_inst2,subst_pairT,subst_ap2]
  exact count_at s _ _ _ _

def flipsAt (h : PTm 2) (i j x : PTm n) :=
  let w := pairT i (pairT j x)
  reversal s (opposite s) (inst2 h i x) (inst2 s.width zero w) (inst2 h j x)
    (inst2 s.width zero (pairT j (pairT i x))) w

def flipsRow (h : PTm 2) (r i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ flipsAt s h (Syn.shift i) (var 0) (Syn.shift x))

def flips (h : PTm 2) (r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ flipsRow s h (Syn.shift r) (var 0) (Syn.shift x))

ipra_subst flipsAt [subst_reversal,subst_inst2,subst_pairT]
ipra_subst flipsRow [Syn.shift_subst,Syn.subst_shift,subst_flipsAt]
ipra_subst flips [Syn.shift_subst,Syn.subst_shift,subst_flipsRow]

theorem reversal_at (v : Γ ⊢[PRAAx] flipsAt s h i j x) :
    Γ ⊢[PRAAx] reversalAt (count s) index h index (bound s) s i j x x := by
  dsimp only [reversalAt]
  refine .andI (bound_at s i j x).eqSymm (.andI (column s _ _ _ _) ?_)
  ipra_rw [bound_at s i j x,bound_at s j i x] using [subst_reversal]
  exact v

theorem reversals (v : Γ ⊢[PRAAx] flips s h r x) :
    Γ ⊢[PRAAx] decoratedReversal (count s) index h index (bound s) s r x x := by
  unfold decoratedReversal reversalRow
  ipra_enter [hi,hj] with [v] using [subst_flips,subst_reversalAt]
  refine reversal_at s ?_
  ipra_elim v at (var 1) with [hi] using [flips,subst_flipsRow]
    at (var 0) with [hj] using [flipsRow,subst_flipsAt]

#print axioms index_at
#print axioms bound_at
#print axioms count_at
#print axioms first_spec
#print axioms column
#print axioms reversal_at
#print axioms reversals

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra.ArrowList
