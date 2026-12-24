import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Cancellation by a unit column on either side -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {u v z : PTm 1}

theorem UnitColumn.cancel_right (a : UnitColumn M x p z)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (e : matEq (algMul p.E p.d u z) (algMul p.E p.d v z) p.d one ∈ theory M x) :
    matEq u v p.d one ∈ theory M x := by
  ipra_derive [e,inv := (a.inverse ord).2,ord]
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [e,inv]
  have h := congrArg (fun w => w * RationalAlgebraQuotient.view c (unitInverse p.E p.e p.d z)) e
  simpa only [_root_.mul_assoc,inv,_root_.mul_one] using h

theorem UnitColumn.cancel_left (a : UnitColumn M x p z)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (e : matEq (algMul p.E p.d z u) (algMul p.E p.d z v) p.d one ∈ theory M x) :
    matEq u v p.d one ∈ theory M x := by
  apply a.cancel_right ord
  ipra_derive [ord,e]
  ipra_alg_expr ord.andE₁.andE₁ with [e]
  rw [_root_.mul_comm,e,_root_.mul_comm]

#print axioms UnitColumn.cancel_right
#print axioms UnitColumn.cancel_left

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
