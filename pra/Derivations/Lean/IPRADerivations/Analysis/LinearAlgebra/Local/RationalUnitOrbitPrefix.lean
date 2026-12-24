import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitProjection

/-! # Prefixes of the orbit product of a unit and their projections -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n v : PTm 1}

theorem UnitColumn.prefix (a : UnitColumn M x p v) (t : PeriodicAction M x p S n) (i : PTm 1) :
    UnitColumn M x p (orbitProduct p.E p.e S p.d v i) := by
  refine ⟨?_,?_⟩
  · ipra_derive [ord := t.source,is' := t.integral,iv := a.integral]
    exact orbitProduct_integer i ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ is' iv
  · ipra_derive [ord := t.source,is' := t.integral,act := t.action,hn := t.positive,
      per := t.period,iv := a.integral,u := a.unit]
    exact ipra_chain [orbitProduct_norm i ord is' act hn per iv,
      congrAp2 powF (.eqRefl i) u,LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base i]

def projectedOrbit (p : OrderProgram) (S v : PTm 1) (π : PTm 2) : PTm 2 :=
  let up (t : PTm 1) : PTm 2 := inst1 t (var 1)
  inst2 π (orbitProduct (up p.E) (up p.e) (up S) (up p.d) (up v) (var 0)) (var 1)

theorem projectedOrbit_at (p : OrderProgram) (S v : PTm 1) (π : PTm 2) (i : PTm 1) :
    read (projectedOrbit p S v π) i = read π (orbitProduct p.E p.e S p.d v i) := by
  change Syn.subst ![i,var 0] (projectedOrbit p S v π) = _
  simp only [projectedOrbit,TranslationTable.read,subst_inst2,subst_orbitProduct,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

#print axioms UnitColumn.prefix
#print axioms projectedOrbit_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
