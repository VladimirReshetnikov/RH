import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoices

/-! # Multiplying a fixed link by a label-dependent column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {S n h m η θ a b v w w' : PTm 1} {T U V : PTm 2}

def unitShift (p : OrderProgram) (U V : PTm 2) : PTm 3 :=
  algMul (inst1 p.E (var 2)) (inst1 p.d (var 2))
    (inst2 U (var 0) (var 2)) (inst2 V (var 1) (var 2))

theorem unitChoice_shift (p : OrderProgram) (U V : PTm 2) (η θ a : PTm 1) :
    unitChoice (unitShift p U V) η θ a =
      algMul p.E p.d (inst2 U (pairT η θ) (var 0)) (inst2 V a (var 0)) := by
  change Syn.subst ![pairT η θ,a,var 0] (unitShift p U V) = _
  simp only [unitShift,subst_algMul,subst_inst1,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    inst1_var]

#print axioms unitChoice_shift

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
