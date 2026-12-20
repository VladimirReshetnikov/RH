import IPRADerivations.Core.Descent

/-! Shifting an instantiated term under a binder shifts all its arguments. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Instantiation

open LeanProofs.ConciseIPRA
open Syn

variable {n : ℕ}

theorem shift_inst1 (β : PTm 1) (x : PTm n) : Syn.shift (inst1 β x) = inst1 β (Syn.shift x) := by
  simp only [Syn.shift, subst_inst1]

theorem shift_inst2 (β : PTm 2) (x y : PTm n) :
    Syn.shift (inst2 β x y) = inst2 β (Syn.shift x) (Syn.shift y) := by
  simp only [Syn.shift, subst_inst2]

theorem substitute_slot (z : PTm 1) : inst1 z (var 1 : PTm 2) = Syn.shift z := by
  simpa only [inst1_var, Syn.shift_var, Fin.succ_zero_eq_one] using (shift_inst1 z (var 0 : PTm 1)).symm

#print axioms shift_inst1
#print axioms shift_inst2
#print axioms substitute_slot

end LeanProofs.IPRA.Instantiation
