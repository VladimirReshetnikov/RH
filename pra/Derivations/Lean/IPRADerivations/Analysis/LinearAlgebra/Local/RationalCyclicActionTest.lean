import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Carry the basis test for multiplicativity to the enlarged order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)
open RationalCyclicProduct (respects respects_matrix)
open RationalMatrixAlgebra (subst_matEq subst_matMul)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol subst_regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S : PTm 1}

theorem respects_of_action (law : ∀ X, preservesAction p p S X ∈ theory M x) :
    respects p.E S p.d ∈ theory M x := by
  rw [respects,bounded_test_iff M x]
  case q => exact .all _ (.all _ (.qf trivial))
  simp only [subst_matEq,subst_matMul,subst_regRep,subst_stdCol,Syn.subst_var,
    InductTactics.subst_one,Syn.inst_zero,Syn.subst_inst_shift]
  exact fun j _ => law (stdCol p.d j)

theorem action_of_respects (op : orderData p.E p.e p.d p.D ∈ theory M x)
    (act : respects p.E S p.d ∈ theory M x) (X : PTm 1) :
    preservesAction p p S X ∈ theory M x :=
  ipra_fact [op,act] => respects_matrix op.andE₁.andE₁ act X

theorem UnitalTransport.respects_matrix (t : UnitalTransport M x p p S)
    (act : respects p.E S p.d ∈ theory M x) :
    respects p.enlarged.E (transportMatrix p p S) p.d ∈ theory M x :=
  respects_of_action (p := p.enlarged)
    (t.matrix (action_of_respects (p := p) t.source act)).2.2.2

#print axioms respects_of_action
#print axioms action_of_respects
#print axioms UnitalTransport.respects_matrix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
