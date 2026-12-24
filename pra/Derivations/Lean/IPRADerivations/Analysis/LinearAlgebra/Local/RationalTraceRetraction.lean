import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicTraceIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts

/-! # Retraction on the image of the cyclic trace

Each standard column of the trace becomes an integral fixed column
in the original basis, where the projection and inclusion compose to the identity. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)
open RationalCyclicProduct (scaledOrbit scaledOrbit_integer)
open RationalIntegralBlocks (integer_mul)
open RationalMatrixAlgebra
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n : PTm 1}

theorem CyclicInclusion.trace_retract (c : CyclicInclusion M x p q S P I n) :
    let A := scaledOrbit (transportMatrix p p S) p.d one n
    matEq (matMul I (matMul P (matMul p.basis A p.d p.d p.d) q.d p.d p.d) p.d q.d p.d)
      (matMul p.basis A p.d p.d p.d) p.d p.d ∈ theory M x := by
  intro A
  let H := matMul p.basis A p.d p.d p.d
  suffices act : sameAction (matMul I (matMul P H q.d p.d p.d) p.d q.d p.d)
      H p.d p.d ∈ theory M x by
    exact ipra_fact [act] => matEq_of_action act
  rw [sameAction,bounded_test_iff M x]
  case q => exact .all _ (.all _ (.qf trivial))
  simp only [subst_matEq,subst_matMul,subst_stdCol,Syn.subst_var,
    InductTactics.subst_one,Syn.inst_zero,Syn.subst_inst_shift]
  intro j hj
  let X := stdCol p.d j
  have t := c.cyclic.descent
  have gen := c.cyclic.generator
  have law := action_of_respects (p := p) gen.source c.cyclic.action
  have fixed := gen.fixed law (t.fixed_trace X)
  have integral := ipra_fact [op := gen.source,is' := t.integral,hj] =>
    integer_mul (OrderProgram.basis_data (p := p) op).andE₁
      (integer_mul (scaledOrbit_integer one n is') (integer_standard hj))
  ipra_derive [ret := c.retract integral fixed]
  refine matEq_trans (matMul_replace_right I p.d (matMul_replace_right P q.d
    (matMul_assoc p.basis A X p.d p.d p.d one))) ?_
  exact matEq_trans ret (matEq_symm (matMul_assoc p.basis A X p.d p.d p.d one))

#print axioms CyclicInclusion.trace_retract

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
