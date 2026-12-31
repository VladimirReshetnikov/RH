import IPRADerivations.Core.Descent
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics

/-! # Changing the parameter of an indexed family

The unary program reads the parameter from a larger input.
The index is passed through unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FamilyComposition

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPoint (L : PTm 2) (y : PTm 1) : PTm 2 := inst2 L (var 0) (inst1 y (var 1))

theorem at_point_value (L : PTm 2) (y : PTm 1) (i x : PTm n) :
    inst2 (atPoint L y) i x = inst2 L i (inst1 y x) := by
  unfold atPoint
  rw [inst2,subst_inst2,subst_inst1,Syn.subst_var,Syn.subst_var]
  rfl

theorem at_point_eq (L : PTm 2) (y : PTm 1) (i : PTm n) {x z : PTm n}
    (h : Γ ⊢[PRAAx] inst1 y x ≐ z) :
    Γ ⊢[PRAAx] inst2 (atPoint L y) i x ≐ inst2 L i z := by
  rw [at_point_value]
  exact congrInst2 _ (.eqRefl _) h

#print axioms at_point_value
#print axioms at_point_eq

end LeanProofs.IPRA.Foundations.FamilyComposition
