import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerProduct

/-! # Bound a product of equal powers by its mixed height -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w z B : PTm 1}

/-- Charge one factor B per pair of powers, with no constant cost at exponent zero. -/
theorem UnitColumn.mixed_power (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (c : UnitColumn M x p z) (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (mix : le (unitSize p.d p.D (algMul p.E p.d v w)) B ∈ theory M x) (k : PTm 1) :
    le (unitSize p.d p.D (powerTimes p.E p.e p.d v (powerTimes p.E p.e p.d w z k) k))
      (pw B k * unitSize p.d p.D z) ∈ theory M x := by
  let P (i : PTm 1) := powerTimes p.E p.e p.d v (powerTimes p.E p.e p.d w z i) i
  have u (i : PTm 1) : UnitColumn M x p (P i) :=
    a.pow_mul (b.pow_mul c ord i) ord i
  let f := powerTimes (Syn.shift p.E) (Syn.shift p.e) (Syn.shift p.d)
  let φ := le (unitSize (Syn.shift p.d) (Syn.shift p.D)
    (f (Syn.shift v) (f (Syn.shift w) (Syn.shift z) (var 0)) (var 0)))
    (pw (Syn.shift B) (var 0) * Syn.shift (unitSize p.d p.D z))
  refine bounded_induction (M := M) (x := x)
    (P := fun i => le (unitSize p.d p.D (P i)) (pw B i * unitSize p.d p.D z) ∈ theory M x)
    k (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,f,P,subst_le,subst_unitSize,subst_powerTimes,PTm.subst_mul,pw,
      subst_ap2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive [l := a.pow_mul_zero (b.pow_mul c ord zero) ord,r := b.pow_mul_zero c ord]
    exact le_congr (l.eqTrans r).eqSymm
      ((congrMul (pw_zero B) (.eqRefl _)).eqTrans (one_mul _)).eqSymm (le_refl _)
  · intro i _ ih
    have eq := (u (succ i)).size_congr ((a.mul b ord).mul (u i) ord) (by
      unfold P powerTimes
      ipra_derive [ord]
      have l := powerValue_succ (Γ := [orderData p.E p.e p.d p.D]) p.E p.e p.d v i
      have r := powerValue_succ (Γ := [orderData p.E p.e p.d p.D]) p.E p.e p.d w i
      ipra_alg_expr ord.andE₁.andE₁ with [l,r]
      rw [l,r]
      ac_rfl)
    ipra_derive [ih,eq,mix,bnd := (a.mul b ord).size_mul (u i) ord]
    have hi := le_trans bnd (le_trans (mul_le_mul_right _ mix) (mul_le_mul_left B ih))
    exact le_congr eq.eqSymm ((mul_assoc _ _ _).eqSymm.eqTrans
      (congrMul ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm) (.eqRefl _))) hi

#print axioms UnitColumn.mixed_power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
