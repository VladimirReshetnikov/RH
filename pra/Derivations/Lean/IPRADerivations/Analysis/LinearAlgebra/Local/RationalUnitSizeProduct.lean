import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerValue

/-! # Height comparisons for powers and triple products of units -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w : PTm 1}

theorem UnitColumn.identity (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    UnitColumn M x p p.e := by
  constructor
  · exact ipra_fact [ord] => ord.andE₂.andE₂.andE₁
  ipra_derive [ord]
  exact norm_unit ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁

theorem UnitColumn.size_power_zero (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    (unitSize p.d p.D (powerValue p.E p.e p.d v zero) ≐ unitSize p.d p.D p.e) ∈ theory M x := by
  refine (a.power ord zero).size_congr (UnitColumn.identity ord) ?_
  ipra_derive []
  exact powerValue_zero _ _ _ _

theorem UnitColumn.size_power_succ (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (i : PTm 1) :
    (unitSize p.d p.D (powerValue p.E p.e p.d v (succ i)) ≐
      unitSize p.d p.D (algMul p.E p.d v (powerValue p.E p.e p.d v i))) ∈ theory M x := by
  refine (a.power ord (succ i)).size_congr (a.mul (a.power ord i) ord) ?_
  ipra_derive []
  exact powerValue_succ _ _ _ _ _

theorem UnitColumn.size_triple {z : PTm 1}
    (a : UnitColumn M x p v) (b : UnitColumn M x p w) (c : UnitColumn M x p z)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    le (unitSize p.d p.D (algMul p.E p.d v (algMul p.E p.d w z)))
      (unitSize p.d p.D (algMul p.E p.d v w) * unitSize p.d p.D z) ∈ theory M x := by
  have eq := ((a.mul b ord).mul c ord).size_congr (a.mul (b.mul c ord) ord) (by
    ipra_derive [ord]
    ipra_alg_expr ord.andE₁.andE₁)
  ipra_derive [eq,h := (a.mul b ord).size_mul c ord]
  exact le_congr eq (.eqRefl _) h

#print axioms UnitColumn.identity
#print axioms UnitColumn.size_power_zero
#print axioms UnitColumn.size_power_succ
#print axioms UnitColumn.size_triple

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
