import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.FiniteKeyLookup
import IPRADerivations.Foundations.Iteration

/-! # Descending past the first occurrence of a key

From a positive index i, look up its key among positions 1 through i.
The next index is the predecessor of the first matching position.
Zero stays fixed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.KeyDescent

open_ipra
open BoundedReflection (nB ex_least)
open FiniteKeyLookup (lookup subst_lookup hit test test_at)
open TraceInvariant (run runF run_zero run_succ run_add)
open Iteration (subst_run)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j x : PTm n}

def nextIndex (f : PTm 2) (i x : PTm n) := lookup (shiftBody f) i x (inst2 f i x)

ipra_subst nextIndex [subst_lookup,subst_inst2]

theorem nextIndex_le (f : PTm 2) (i x : PTm n) : Γ ⊢[PRAAx] le (nextIndex f i x) i :=
  (Search.search_spec (f := nB (test (shiftBody f))) i zero (pairT x (inst2 f i x))).andE₁

theorem nextIndex_zero (f : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] nextIndex f zero x ≐ zero :=
  le_antisymm (nextIndex_le f zero x) (zero_le _)

theorem nextIndex_spec (f : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] lt (nextIndex f i x) i ⋏
      inst2 f (succ (nextIndex f i x)) x ≐ inst2 f i x := by
  have hi' := Common.pos_of_one_le hi
  have same : Γ ⊢[PRAAx] inst2 (shiftBody f) (pred i) x ≐ inst2 f i x := by
    rw [inst2_shiftBody]
    exact congrInst2 f hi'.eqSymm (.eqRefl x)
  have found := hit (Common.pred_lt hi') same
  unfold nextIndex
  exact .andI found.andE₁ (by simpa only [inst2_shiftBody] using found.andE₂)

/-- Every positive index at or below the new index has a different key. -/
theorem nextIndex_excludes {f : PTm 2} (hj : Γ ⊢[PRAAx] le one j)
    (bound : Γ ⊢[PRAAx] le j (nextIndex f i x)) :
    Γ ⊢[PRAAx] neg (inst2 f i x ≐ inst2 f j x) := by
  have hj' := Common.pos_of_one_le hj
  have miss := ex_least (test (shiftBody f)) (N := i) (x := pairT x (inst2 f i x))
    (lt_of_lt_of_le (Common.pred_lt hj') bound)
  have e := (test_at (shiftBody f) (pred j) x (inst2 f i x)).eqSymm.eqTrans miss
  rw [inst2_shiftBody] at e
  refine .impI ((Common.ne_of_eqb_zero e).wk.impE ?_)
  exact (congrInst2 f hj'.wk.eqSymm (.eqRefl x)).eqTrans Prf.hyp0.eqSymm

def step (f : PTm 2) : PTm 2 := nextIndex f (var 0) (var 1)
def index (f : PTm 2) (t I x : PTm n) := run (step f) t I x

ipra_subst index [subst_run]

theorem index_zero (f : PTm 2) (I x : PTm n) : Γ ⊢[PRAAx] index f zero I x ≐ I :=
  run_zero (step f) I x

theorem index_succ (f : PTm 2) (t I x : PTm n) :
    Γ ⊢[PRAAx] index f (succ t) I x ≐ nextIndex f (index f t I x) x := by
  have read (a : PTm n) : inst2 (step f) a x = nextIndex f a x := by
    simp only [inst2,step,subst_nextIndex,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold index
  simpa only [read] using run_succ (Γ := Γ) (step f) t I x

theorem index_le (f : PTm 2) (t I x : PTm n) : Γ ⊢[PRAAx] le (index f t I x) I := by
  ipra_induct t using [subst_index,subst_le]
  · exact le_congr (index_zero f I x).eqSymm (.eqRefl _) (le_refl _)
  · exact le_trans (le_congr (index_succ f _ _ _).eqSymm (.eqRefl _)
      (nextIndex_le f _ _)) Prf.hyp0

theorem index_antitone (f : PTm 2) (I x : PTm n) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (index f j I x) (index f i I x) := by
  have e := (congrAp2 (runF (step f)) (eq_add_of_le h) (.eqRefl (pairT I x))).eqTrans
    (run_add (step f) i (monus j i) I x)
  exact le_congr e.eqSymm (.eqRefl _) (index_le f (monus j i) (index f i I x) x)

theorem index_distinct {f : PTm 2} {I : PTm n} (h : Γ ⊢[PRAAx] lt i j)
    (live : Γ ⊢[PRAAx] le one (index f j I x)) :
    Γ ⊢[PRAAx] neg (inst2 f (index f i I x) x ≐ inst2 f (index f j I x) x) :=
  nextIndex_excludes live
    (le_congr (.eqRefl _) (index_succ f i I x) (index_antitone f I x h))

#print axioms subst_nextIndex
#print axioms nextIndex_le
#print axioms nextIndex_zero
#print axioms nextIndex_spec
#print axioms nextIndex_excludes
#print axioms subst_index
#print axioms index_zero
#print axioms index_succ
#print axioms index_le
#print axioms index_antitone
#print axioms index_distinct

end LeanProofs.IPRA.Foundations.KeyDescent
