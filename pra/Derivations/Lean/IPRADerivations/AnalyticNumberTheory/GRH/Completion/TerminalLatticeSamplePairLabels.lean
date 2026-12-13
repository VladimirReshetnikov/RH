import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedySequence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslateTuple
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslateStack

/-! The greedy choice stays in the advertised translate range
for every score. This also fixes the size of the stack before
the choice of any translate. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length empty_length entry_congr)
open LeanProofs.IPRA.Foundations.ApproximateWitness (argmin_spec)
open SpreadGreedySequence (history append chosen subst_history subst_append)
open SpreadTranslateTuple (labels subst_labels push nil size earlier last)
open SpreadTranslateStack (width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (q : PTm 2) (K y : PTm n)

theorem history_zero :
    Γ ⊢[PRAAx] history q zero y ≐ zero := by
  simpa [history] using rec2_zero (Γ := Γ) zero (append q (var 1) (var 2)) y

theorem history_succ :
    Γ ⊢[PRAAx] history q (succ K) y ≐ push (history q K y) (chosen q (history q K y) y) := by
  change Γ ⊢[PRAAx] history q (succ K) y ≐ append q (history q K y) y
  simpa only [history,subst_append,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    (rec2_succ (Γ := Γ) zero (append q (var 1) (var 2)) K y)

theorem history_length :
    Γ ⊢[PRAAx] length (labels (history q K y)) ≐ K := by
  ipra_induct K using [subst_length,subst_labels,subst_history]
  · ipra_rw [history_zero] using [subst_length,subst_labels]
    exact (congrFst nil).eqTrans empty_length
  · ipra_step [ih] using [subst_length,subst_labels,subst_history]
    ipra_rw [history_succ] using [subst_length,subst_labels]
    exact (size _ _).eqTrans (congrSucc ih)

theorem history_width (s : PTm n) :
    Γ ⊢[PRAAx] width (history q K y) s ≐ K*s :=
  congrMul (history_length q K y) (.eqRefl _)

theorem history_bound (i : PTm n) :
    Γ ⊢[PRAAx] lt i (length (labels (history q K y))) ⟶ le (entry (labels (history q K y)) i) (fstT y) := by
  ipra_induct K using [subst_length,subst_labels,subst_history,subst_entry]
  · ipra_enter [hi]
    exact le_lt_absurd _ (zero_le _) (lt_congr (.eqRefl _) (history_length _ _ _) hi)
  · ipra_step [ih] using [subst_length,subst_labels,subst_history,subst_entry]
    ipra_enter [hi] with [ih] using [subst_length,subst_labels,subst_history,subst_entry]
    ipra_scope k sh Δ shifting [y,i]
    let b := history q k y'
    let g := chosen q b y'
    have small := Order.le_of_lt_succ (lt_congr (.eqRefl i')
      ((history_length q (succ k) y').eqTrans (congrSucc (history_length q k y').eqSymm)) hi)
    ipra_rw [history_succ] using [subst_entry,subst_labels]
    ipra_cases (lt_or_eq_of_le small) as [lt,eq] with [ih]
    · exact le_congr (earlier b g i' lt).eqSymm (.eqRefl _) (ih.impE lt)
    · exact le_congr ((entry_congr (.eqRefl _) eq).eqTrans (last b g)).eqSymm (.eqRefl _)
        (argmin_spec q (fstT y') (pairT b y')).andE₁

#print axioms history_zero
#print axioms history_succ
#print axioms history_length
#print axioms history_width
#print axioms history_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
