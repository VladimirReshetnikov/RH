import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedUnitTag
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoices

/-! # Reading a choice for the units at a fixed address and its reference -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

def periodicClassAction (p : OrderProgram) (S k : PTm 1) : PTm 2 :=
  normReader p p (actionReader S p.d) one k

def unitReference (p : OrderProgram) (S n k : PTm 1) (T : PTm 2) : PTm 2 :=
  p.fixedTagRep (periodicClassAction p S k) (fixedUnitTag p S n T)

def matchedUnitReader (p : OrderProgram) (S n k : PTm 1) (T : PTm 2) (W : PTm 3) : PTm 3 :=
  let j := inst2 (unitReference p S n k T) (var 0) (var 2)
  let η := inst2 (fixedUnitReader p S n) (var 0) (var 2)
  let θ := inst2 (fixedUnitReader p S n) j (var 2)
  inst3 W (pairT η θ) (var 1) (var 2)

theorem matchedUnitReader_at (p : OrderProgram) (S n k : PTm 1) (T : PTm 2) (W : PTm 3)
    (i a : PTm 1) :
    inst3 (matchedUnitReader p S n k T W) i a (var 0) =
      unitChoice W (inst2 (fixedUnitReader p S n) i (var 0))
        (inst2 (fixedUnitReader p S n) (inst2 (unitReference p S n k T) i (var 0)) (var 0)) a := by
  change Syn.subst ![i,a,var 0] (matchedUnitReader p S n k T W) = _
  simp only [matchedUnitReader,unitChoice,subst_inst3,subst_pairT,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

#print axioms matchedUnitReader_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
