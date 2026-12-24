import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitContraction

/-! # Iterating a contraction up to any prescribed positive exponent -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w C D E r : PTm 1}

theorem UnitContraction.power_drop (h : UnitContraction M x p v (unitInverse p.E p.e p.d w) C D)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (a : UnitColumn M x p v)
    (b : UnitColumn M x p w) (cap : le (unitSize p.d p.D v) E ∈ theory M x)
    (large : lt (D * (pw E r * unitSize p.d p.D p.e)) (unitSize p.d p.D w) ∈ theory M x)
    (pos : le one C ∈ theory M x) (hr : le one r ∈ theory M x) :
    lt (C * height (powerTimes p.E p.e p.d v w r) p.d) (height w p.d) ∈ theory M x := by
  let φ := le (unitSize (Syn.shift p.d) (Syn.shift p.D)
    (powerTimes (Syn.shift p.E) (Syn.shift p.e) (Syn.shift p.d)
      (Syn.shift v) (Syn.shift w) (var 0))) (Syn.shift (unitSize p.d p.D w))
  have small (k : PTm 1) (hk : le k r ∈ theory M x) :
      le (unitSize p.d p.D (powerTimes p.E p.e p.d v w k)) (unitSize p.d p.D w) ∈ theory M x := by
    refine bounded_induction (M := M) (x := x)
      (P := fun i => le (unitSize p.d p.D (powerTimes p.E p.e p.d v w i))
        (unitSize p.d p.D w) ∈ theory M x)
      k (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
    · intro i
      simp only [φ,subst_le,subst_unitSize,subst_powerTimes,
        Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    · ipra_derive [eq := a.pow_mul_zero b ord]
      exact le_congr eq.eqSymm (.eqRefl _) (le_refl _)
    · intro i hi ih
      have ir := ipra_fact [hi,hk] => le_trans (le_of_lt hi) hk
      exact ipra_fact [pos,step := h.step ord a b cap large ir ih] => ScaledDescent.weaken pos step
  have stop := ipra_fact [hr] => le_of_lt (Common.pred_lt (Common.pos_of_one_le hr))
  ipra_derive [hr,step := h.step ord a b cap large stop (small _ stop)]
  ipra_rw [← Common.pos_of_one_le hr] at step using [subst_lt,subst_unitSize,subst_powerTimes]
  unfold unitSize at step
  exact Order.lt_of_mul_lt_mul_left (c := factor p.d p.D) (lt_congr (by ipra_ring) (.eqRefl _) step)

#print axioms UnitContraction.power_drop

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
