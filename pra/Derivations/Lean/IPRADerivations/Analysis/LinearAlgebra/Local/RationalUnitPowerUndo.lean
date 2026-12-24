import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerProduct

/-! # Removing a power of a unit with bounded inverse -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w : PTm 1}

theorem UnitColumn.undo_mul (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) {C : PTm 1}
    (cap : le (unitSize p.d p.D (unitInverse p.E p.e p.d v)) C ∈ theory M x) :
    le (unitSize p.d p.D w) (C * unitSize p.d p.D (algMul p.E p.d v w)) ∈ theory M x := by
  obtain ⟨u,inv⟩ := a.inverse ord
  have eq := (u.mul (a.mul b ord) ord).size_congr b (by
    ipra_derive [ord,inv]
    have c := ord.andE₁.andE₁
    ipra_alg_expr c with [inv]
    linear_combination RationalAlgebraQuotient.view c w * inv)
  ipra_derive [eq,cap,h := u.size_mul (a.mul b ord) ord]
  exact le_congr eq (.eqRefl _) (le_trans h (mul_le_mul_right _ cap))

theorem UnitColumn.undo_power (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) {C : PTm 1}
    (cap : le (unitSize p.d p.D (unitInverse p.E p.e p.d v)) C ∈ theory M x) (k : PTm 1) :
    le (unitSize p.d p.D w)
      (pw C k * unitSize p.d p.D (powerTimes p.E p.e p.d v w k)) ∈ theory M x := by
  let φ := le (Syn.shift (unitSize p.d p.D w)) (pw (Syn.shift C) (var 0) *
    unitSize (Syn.shift p.d) (Syn.shift p.D) (powerTimes (Syn.shift p.E) (Syn.shift p.e)
      (Syn.shift p.d) (Syn.shift v) (Syn.shift w) (var 0)))
  refine bounded_induction (M := M) (x := x)
    (P := fun i => le (unitSize p.d p.D w)
      (pw C i * unitSize p.d p.D (powerTimes p.E p.e p.d v w i)) ∈ theory M x)
    k (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,subst_le,subst_unitSize,subst_powerTimes,PTm.subst_mul,pw,subst_ap2,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive [z := a.pow_mul_zero b ord]
    exact le_congr (.eqRefl _) ((congrMul (pw_zero C) z).eqTrans (one_mul _)).eqSymm (le_refl _)
  · intro i _ ih
    ipra_derive [ih,e := a.pow_mul_succ b ord i,h := a.undo_mul (a.pow_mul b ord i) ord cap]
    refine le_congr (.eqRefl _) ?_ (le_trans ih (mul_le_mul_left (pw C i) h))
    exact (mul_assoc _ _ _).eqSymm.eqTrans (congrMul (pw_succ C i).eqSymm e.eqSymm)

#print axioms UnitColumn.undo_mul
#print axioms UnitColumn.undo_power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
