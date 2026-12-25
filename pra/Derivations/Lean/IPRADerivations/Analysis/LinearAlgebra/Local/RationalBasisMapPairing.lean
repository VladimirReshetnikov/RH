import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFunctionalPullback
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderBasisMap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Changing the basis in a functional pairing

The matrix representing (x,y) ↦ R(xy) transforms by congruence.
Only multiplication by the standard columns needs to be tested. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_test_iff)
open GaussianRationalRowIndependence (transpose)
open RationalFunctionalPairing (apply_pullback form)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {L : PTm 1}

theorem form_of_action (R : PTm 1) (op : orderData p.E p.e p.d p.D ∈ theory M x)
    (oq : orderData q.E q.e q.d q.D ∈ theory M x)
    (law : ∀ j, lt j q.d ∈ theory M x → preservesAction q p L (stdCol q.d j) ∈ theory M x) :
    matEq (form q.E q.d (matMul R L one p.d q.d))
      (matMul (matMul (transpose L p.d q.d) (form p.E p.d R) q.d p.d p.d) L q.d p.d q.d)
      q.d q.d ∈ theory M x := by
  let A := form q.E q.d (matMul R L one p.d q.d)
  let B := matMul (transpose L p.d q.d) (form p.E p.d R) q.d p.d p.d
  suffices act : sameAction A (matMul B L q.d p.d q.d) q.d q.d ∈ theory M x by
    exact ipra_fact [act] => matEq_of_action act
  rw [sameAction,bounded_test_iff M x]
  case q => exact .all _ (.all _ (.qf trivial))
  simp only [subst_matEq,subst_matMul,subst_stdCol,Syn.subst_var,
    InductTactics.subst_one,Syn.inst_zero,Syn.subst_inst_shift]
  intro j hj
  ipra_derive [op,oq,h := law j hj]
  exact matEq_trans (apply_pullback R op.andE₁.andE₁ oq.andE₁.andE₁ h)
    (matEq_symm (matMul_assoc B L (stdCol q.d j) q.d p.d q.d one))

theorem OrderProgram.basisMap_form (R : PTm 1) (op : orderData p.E p.e p.d p.D ∈ theory M x) :
    matEq (form p.enlarged.E p.d (matMul R p.basisMap one p.d p.d))
      (matMul (matMul (transpose p.basisMap p.d p.d) (form p.E p.d R) p.d p.d p.d)
        p.basisMap p.d p.d p.d) p.d p.d ∈ theory M x := by
  refine form_of_action (p := p) (q := p.enlarged) R op
    (ipra_fact [op] => OrderProgram.enlarged_data (p := p) op) ?_
  exact fun j _ => ipra_fact [op] => OrderProgram.basisMap_action (p := p) (stdCol p.d j) op

#print axioms form_of_action
#print axioms OrderProgram.basisMap_form

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
