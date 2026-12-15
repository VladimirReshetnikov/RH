import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Core.BinderTactics

/-! # Divisibility of every entry in a finite sequence -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceDivisibility

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiple (p D Z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶ rem (entry (Syn.shift Z) (var 0)) (Syn.shift p) ≐ zero)
ipra_subst multiple [Syn.subst_shift,Syn.shift_subst,subst_entry,rem,subst_ap2]

theorem multiple_at_entry (p D X l : PTm n) (h : Γ ⊢[PRAAx] multiple p D X)
    (hl : Γ ⊢[PRAAx] lt l D) : Γ ⊢[PRAAx] dvd p (entry X l) := by
  ipra_elim h at l with [hl] using [multiple,subst_entry,dvd]

#print axioms multiple_at_entry

end LeanProofs.IPRA.Foundations.SequenceDivisibility
