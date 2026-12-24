import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSizeProduct

/-! # Division of unit columns with an inverse height bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w I : PTm 1}

/-- Divide v by the unit w, retaining both the product identity and the
bound needed to estimate the evaluation error. -/
theorem UnitColumn.divide (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (cap : le (unitSize p.d p.D (unitInverse p.E p.e p.d w)) I ∈ theory M x) :
    let z := algMul p.E p.d (unitInverse p.E p.e p.d w) v
    UnitColumn M x p z ∧ matEq (algMul p.E p.d w z) v p.d one ∈ theory M x ∧
      le (unitSize p.d p.D z) (I * unitSize p.d p.D v) ∈ theory M x := by
  obtain ⟨u,inv⟩ := b.inverse ord
  refine ⟨u.mul a ord,?_,?_⟩
  · ipra_derive [ord,inv]
    have c := ord.andE₁.andE₁
    ipra_alg_expr c with [inv]
    linear_combination RationalAlgebraQuotient.view c v * inv
  · exact ipra_fact [prod := u.size_mul a ord,cap] => le_trans prod (mul_le_mul_right _ cap)

#print axioms UnitColumn.divide

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
