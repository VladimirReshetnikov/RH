import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSteps
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumn
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Natural powers of integral units -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalIntegralBlocks (integerRect)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v : PTm 1}

theorem UnitColumn.power (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (k : PTm 1) :
    UnitColumn M x p (powerValue p.E p.e p.d v k) := by
  have integral (i : PTm 1) : integerRect (powerValue p.E p.e p.d v i) p.d one ∈ theory M x := by
    ipra_derive [ord,iv := a.integral]
    exact integer_powerValue i ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ iv
  refine ⟨integral k,?_⟩
  let φ := norm (Syn.shift p.E) (Syn.shift p.d)
    (powerValue (Syn.shift p.E) (Syn.shift p.e) (Syn.shift p.d) (Syn.shift v) (var 0)) ≐ one
  refine bounded_induction (M := M) (x := x)
    (P := fun i => (norm p.E p.d (powerValue p.E p.e p.d v i) ≐ one) ∈ theory M x)
    k (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,Fm.subst_eq,subst_norm,subst_powerValue,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero,InductTactics.subst_one]
  · ipra_derive [ord]
    exact (norm_congr p.E (powerValue_zero p.E p.e p.d v)).eqTrans
      (norm_unit ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁)
  · intro i _ ih
    ipra_derive [ord,iv := a.integral,iw := integral i,hv := a.unit,ih]
    exact ipra_chain [norm_congr p.E (powerValue_succ p.E p.e p.d v i),
      ← norm_product ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ iv iw,
      congrMul hv ih,one_mul one]

#print axioms UnitColumn.power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
