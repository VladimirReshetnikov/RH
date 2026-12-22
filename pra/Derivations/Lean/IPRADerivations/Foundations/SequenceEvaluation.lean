import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.MasterCertificate

/-! # Evaluate an open term at the entries of a coded sequence -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceEvaluation

open_ipra
open MasterCertificate (entry subst_entry sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def applyEntry (f : PTm 2) : PTm 2 :=
  inst2 f (entry (fstT (var 1)) (var 0)) (sndT (var 1))

theorem apply_entry_at (f : PTm 2) (A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (applyEntry f) i (pairT A x) ≐ inst2 f (entry A i) x := by
  ipra_eval! [applyEntry,subst_inst2,subst_entry]

theorem map_at (f : PTm 2) (A x i N : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (sequence (applyEntry f) N (pairT A x)) i ≐ inst2 f (entry A i) x :=
  (sequence_decode _ hi).eqTrans (apply_entry_at f A x i)

#print axioms apply_entry_at
#print axioms map_at

end LeanProofs.IPRA.Foundations.SequenceEvaluation
