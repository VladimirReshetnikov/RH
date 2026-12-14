import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Foundations.SequencePrefix

/-! # Agreement of prefixes as an equality of sequence codes

The equality can serve as a quantifier-free induction invariant
even when the two sequences vary with the induction index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequencePrefix

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def readEntry : PTm 2 := entry (var 1) (var 0)

def prefixThrough (A j : PTm n) := sequence readEntry (succ j) A
ipra_subst prefixThrough [subst_sequence]

theorem prefix_through_entry {A j i : PTm n} (hi : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] entry (prefixThrough A j) i ≐ entry A i := by
  refine (sequence_decode readEntry (Common.lt_succ_of_le hi)).eqTrans ?_
  ipra_eval [readEntry,subst_entry]

theorem prefix_through_eq {A B j : PTm n} (h : Γ ⊢[PRAAx] sameThrough A B j) :
    Γ ⊢[PRAAx] prefixThrough A j ≐ prefixThrough B j := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_sameThrough,subst_sequence]
  have low := Common.le_of_lt_succ hi
  exact (prefix_through_entry low).eqTrans ((same_through_at h low).eqTrans (prefix_through_entry low).eqSymm)

theorem same_through_of_prefix_eq {A B j : PTm n}
    (h : Γ ⊢[PRAAx] prefixThrough A j ≐ prefixThrough B j) :
    Γ ⊢[PRAAx] sameThrough A B j := by
  unfold sameThrough
  ipra_enter [hi] with [h] using [subst_prefixThrough]
  exact (prefix_through_entry hi).eqSymm.eqTrans
    ((entry_congr h (.eqRefl _)).eqTrans (prefix_through_entry hi))

#print axioms prefix_through_entry
#print axioms prefix_through_eq
#print axioms same_through_of_prefix_eq

end LeanProofs.IPRA.Foundations.SequencePrefix
