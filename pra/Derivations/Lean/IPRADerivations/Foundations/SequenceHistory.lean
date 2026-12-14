import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.SequenceComposition

/-! # Primitive recursion retaining every earlier value

The history through index N contains N+1 values. To compute the value
at i+1, the step receives i, the entire history through i and the
fixed parameter. Extending the history preserves all earlier entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Foundations.SequenceHistory

open_ipra exports
open MasterCertificate (entry sequence subst_sequence subst_entry sequence_decode sequence_length)
open SequenceComposition (length append subst_append subst_length append_length append_left append_right entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def single (a : PTm n) := sequence (var 1) one a
ipra_subst single [subst_sequence]

private theorem single_length (a : PTm n) : Γ ⊢[PRAAx] length (single a) ≐ one :=
  sequence_length _ _ _

private theorem single_entry (a : PTm n) : Γ ⊢[PRAAx] entry (single a) zero ≐ a :=
  sequence_decode (var 1) (x := a) (le_refl one)

def history (start : PTm 1) (step : PTm 3) (N x : PTm n) :=
  ap2 (rec2 (single start) (append (var 1) (single step))) N x
ipra_subst history [subst_ap2]

variable (start : PTm 1) (step : PTm 3)

private theorem history_zero (x : PTm n) :
    Γ ⊢[PRAAx] history start step zero x ≐ single (inst1 start x) := by
  simpa only [history,subst_single,inst1] using
    rec2_zero (Γ := Γ) (single start) (append (var 1) (single step)) x

private theorem history_succ (N x : PTm n) :
    let H := history start step N x
    Γ ⊢[PRAAx] history start step (succ N) x ≐ append H (single (inst3 step N H x)) := by
  simpa only [history,subst_append,subst_single,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst3] using
    rec2_succ (Γ := Γ) (single start) (append (var 1) (single step)) N x

theorem history_length (N x : PTm n) :
    Γ ⊢[PRAAx] length (history start step N x) ≐ succ N := by
  ipra_induct N using [subst_length,subst_history]
  · exact (congrFst (history_zero start step _)).eqTrans (single_length _)
  · ipra_step [ih] using [subst_length,subst_history]
    refine (congrFst (history_succ start step _ _)).eqTrans ((append_length _ _).eqTrans ?_)
    exact (congrAdd ih (single_length _)).eqTrans (succ_eq_add_one _).eqSymm

private theorem keep_entry (i j x : PTm n) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] entry (history start step (succ i) x) j ≐ entry (history start step i x) j := by
  refine (entry_congr (history_succ start step i x) (.eqRefl _)).eqTrans (append_left ?_)
  exact lt_congr (.eqRefl _) (history_length start step i x).eqSymm (Common.lt_succ_of_le hj)

private theorem keep_prefix (i j x k : PTm n) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] entry (history start step (i+k) x) j ≐ entry (history start step i x) j := by
  ipra_induct k using [subst_entry,subst_history]
  · exact entry_congr (congrAp2 _ (add_zero _) (.eqRefl _)) (.eqRefl _)
  · ipra_step [ih] with [hj] using [subst_entry,subst_history]
    refine (entry_congr (congrAp2 _ (add_succ _ _) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
    exact (keep_entry start step _ _ _ (le_trans hj (le_add_right _ _))).eqTrans ih

theorem history_prefix (N x i j : PTm n) (hi : Γ ⊢[PRAAx] le i N) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] entry (history start step i x) j ≐ entry (history start step N x) j := by
  refine (keep_prefix start step i j x (monus N i) hj).eqSymm.eqTrans ?_
  exact entry_congr (congrAp2 _ (eq_add_of_le hi).eqSymm (.eqRefl _)) (.eqRefl _)

theorem history_initial (N x : PTm n) :
    Γ ⊢[PRAAx] entry (history start step N x) zero ≐ inst1 start x := by
  refine (history_prefix start step N x zero zero (zero_le _) (zero_le _)).eqSymm.eqTrans ?_
  exact (entry_congr (history_zero start step _) (.eqRefl _)).eqTrans (single_entry _)

theorem history_next (N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (history start step N x) (succ i) ≐ inst3 step i (history start step i x) x := by
  refine (history_prefix start step N x (succ i) (succ i) hi (le_refl _)).eqSymm.eqTrans ?_
  let H := history start step i x
  let t := inst3 step i H x
  have idx := ((add_zero (Γ := Γ) (length H)).eqTrans (history_length start step i x)).eqSymm
  have pos : Γ ⊢[PRAAx] lt zero (length (single t)) :=
    lt_congr (.eqRefl _) (single_length _).eqSymm (le_refl one)
  exact (entry_congr (history_succ start step i x) idx).eqTrans
    ((append_right pos).eqTrans (single_entry _))

#print axioms subst_history
#print axioms history_length
#print axioms history_prefix
#print axioms history_initial
#print axioms history_next

end LeanProofs.IPRA.Foundations.SequenceHistory
