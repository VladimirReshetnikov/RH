import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.SequenceEntries

/-! # Equality of prefixes as a quantifier-free induction invariant

To compare two sequences through a variable length, it suffices to
establish equality at each index under agreement at all lower indices.
The invariant compares the stacks of the two lists of earlier entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceComposition

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode stack stack_zero stack_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readEntry : PTm 2 := entry (var 1) (var 0)

theorem read_entry (A i : PTm n) :
    Γ ⊢[PRAAx] inst2 readEntry i A ≐ entry A i := by
  simp only [readEntry, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

def samePrefix (A B j : PTm n) :=
  stack readEntry j A ≐ stack readEntry j B
ipra_subst samePrefix

theorem same_prefix_at {A B j i : PTm n}
    (eq : Γ ⊢[PRAAx] samePrefix A B j) (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  have nodes : Γ ⊢[PRAAx] sequence readEntry j A ≐ sequence readEntry j B :=
    Common.congrPairT (.eqRefl _) eq
  refine ((sequence_decode readEntry hi).eqTrans (read_entry A i)).eqSymm.eqTrans ?_
  exact (entry_congr nodes (.eqRefl _)).eqTrans
    ((sequence_decode readEntry hi).eqTrans (read_entry B i))

theorem same_prefix_succ {A B j : PTm n}
    (ih : Γ ⊢[PRAAx] samePrefix A B j) (eq : Γ ⊢[PRAAx] entry A j ≐ entry B j) :
    Γ ⊢[PRAAx] samePrefix A B (succ j) := by
  refine (stack_succ readEntry j A).eqTrans (Prf.eqTrans ?_ (stack_succ readEntry j B).eqSymm)
  exact Common.congrPairT ((read_entry A j).eqTrans (eq.eqTrans (read_entry B j).eqSymm)) ih

theorem same_prefix_induction (A B N : PTm n)
    (step : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      samePrefix (Syn.shift A) (Syn.shift B) (var 0) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] samePrefix A B N := by
  ipra_induct_upto N (trivial) using [subst_samePrefix]
  · exact (stack_zero readEntry A).eqTrans (stack_zero readEntry B).eqSymm
  · ipra_step [ih,hi] using [subst_samePrefix]
    exact same_prefix_succ ih ((step.allOpen.wk2.impE hi).impE ih)

#print axioms read_entry
#print axioms same_prefix_at
#print axioms same_prefix_succ
#print axioms same_prefix_induction

end LeanProofs.IPRA.Foundations.SequenceComposition
