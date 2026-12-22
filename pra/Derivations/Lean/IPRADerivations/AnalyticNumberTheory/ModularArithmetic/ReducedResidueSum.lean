import IPRADerivations.Foundations.FilteredSequenceSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidues

/-! # Replace a sum supported on units by a sum over the unit labels -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (list_length sum_list entry_valid)
open LeanProofs.IPRA.Foundations.SequenceEvaluation (applyEntry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem label_bit (Q i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi Q)) :
    Γ ⊢[PRAAx] eqb (gcd (label Q i) Q) one ≐ one := by
  have n := (count_exact (Γ := Γ) Q).eqSymm.eqTrans (list_length totBody Q Q)
  have live := entry_valid totBody Q Q i (lt_congr (.eqRefl _) n hi)
  rw [inst2_tot] at live
  exact eqb_of_eq (Common.eq_of_eqb_ne live)

theorem sum_labels (f : PTm 2) (Q x : PTm n)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      (eqb (gcd (var 0) (Syn.shift Q)) one ≐ zero) ⟶ (inst2 f (var 0) (Syn.shift x) ≐ zero))) :
    Γ ⊢[PRAAx] ap2 (sumF (applyEntry f)) (phi Q) (pairT (labels Q) x) ≐ ap2 (sumF f) Q x := by
  have count := (count_exact (Γ := Γ) Q).eqSymm.eqTrans (list_length totBody Q Q)
  refine (congrAp2 (sumF (applyEntry f)) count (.eqRefl _)).eqTrans (sum_list totBody f Q Q x ?_)
  rw [inst2_tot]
  exact off

#print axioms label_bit
#print axioms sum_labels

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
