import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSizeProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerValue
import IPRADerivations.Core.Powers

/-! # An upper bound for the size of a power of a unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v : PTm 1}

theorem UnitColumn.power_upper (a : UnitColumn M x p v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (k : PTm 1) :
    le (unitSize p.d p.D (powerValue p.E p.e p.d v k))
      (pw (unitSize p.d p.D v) k * unitSize p.d p.D p.e) ∈ theory M x := by
  let φ := le (unitSize (Syn.shift p.d) (Syn.shift p.D)
    (powerValue (Syn.shift p.E) (Syn.shift p.e) (Syn.shift p.d) (Syn.shift v) (var 0)))
    (pw (Syn.shift (unitSize p.d p.D v)) (var 0) * Syn.shift (unitSize p.d p.D p.e))
  refine bounded_induction (M := M) (x := x)
    (P := fun i => le (unitSize p.d p.D (powerValue p.E p.e p.d v i))
      (pw (unitSize p.d p.D v) i * unitSize p.d p.D p.e) ∈ theory M x)
    k (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,subst_le,subst_unitSize,subst_powerValue,PTm.subst_mul,pw,subst_ap2,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  · ipra_derive [e := a.size_power_zero ord]
    exact le_congr e.eqSymm ((congrMul (pw_zero _) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
      (le_refl _)
  · intro i _ ih
    ipra_derive [ih,e := a.size_power_succ ord i,h := a.size_mul (a.power ord i) ord]
    refine le_congr e.eqSymm ?_ (le_trans h (mul_le_mul_left _ ih))
    exact (mul_assoc _ _ _).eqSymm.eqTrans
      (congrMul ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm) (.eqRefl _))

#print axioms UnitColumn.power_upper

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
