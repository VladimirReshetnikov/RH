import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductStep

/-! # Units under a periodic action, its orbit product and inversion -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalCyclicProduct
open RationalIntegralBlocks (integer_mul)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra (matMul matEq_trans matEq_symm matMul_congr_left matMul_congr_right)
open RationalStarAlgebraTraceForm (regRep regRep_congr_matEq)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n v : PTm 1}

theorem UnitColumn.action (a : UnitColumn M x p v) (t : PeriodicAction M x p S n) :
    UnitColumn M x p (matMul S v p.d p.d one) := by
  refine ⟨ipra_fact [is' := t.integral,iv := a.integral] => integer_mul is' iv,?_⟩
  ipra_derive [ord := t.source,is' := t.integral,act := t.action,hn := t.positive,
    per := t.period,iv := a.integral,u := a.unit]
  exact (conjugate_norm ord is' act hn per iv).eqTrans u

theorem UnitColumn.orbit (a : UnitColumn M x p v) (t : PeriodicAction M x p S n) :
    FixedUnit M x p S (orbitProduct p.E p.e S p.d v n) := by
  refine ⟨?_,?_,?_⟩
  · ipra_derive [ord := t.source,is' := t.integral,iv := a.integral]
    exact orbitProduct_integer n ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ is' iv
  · ipra_derive [ord := t.source,is' := t.integral,act := t.action,hn := t.positive,
      per := t.period,iv := a.integral,u := a.unit]
    exact ipra_chain [orbitProduct_norm n ord is' act hn per iv,
      congrAp2 powF (.eqRefl n) u,LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base n]
  · ipra_derive [ord := t.source,act := t.action,u := t.unit,per := t.period]
    exact orbitProduct_fixed v ord.andE₁.andE₁ act u per

theorem FixedUnit.inverse (h : FixedUnit M x p S v) (t : PeriodicAction M x p S n) :
    FixedUnit M x p S (unitInverse p.E p.e p.d v) := by
  let w := unitInverse p.E p.e p.d v
  obtain ⟨u,eq⟩ := h.column.inverse t.source
  refine ⟨u.integral,u.unit,?_⟩
  ipra_derive [ord := t.source,act := t.action,unit := t.unit,fix := h.fixed,nv := h.unit,eq]
  apply cancel_left (G := regRep p.E p.d v) (le_congr (.eqRefl _) nv.eqSymm (le_refl one))
  exact ipra_chain matEq_trans [
    matMul_congr_left (matMul S w p.d p.d one) p.d p.d one
      (regRep_congr_matEq (E := p.E) (matEq_symm fix)),
    matEq_symm (respects_at ord.andE₁.andE₁ act v w),
    matMul_congr_right S p.d p.d one eq,unit,matEq_symm eq]

#print axioms UnitColumn.action
#print axioms UnitColumn.orbit
#print axioms FixedUnit.inverse

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
