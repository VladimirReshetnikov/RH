import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakChoice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceRecoveryScale

/-! # Using one reconstruction matrix at both scales -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PeakPlan

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {J B n q S : PTm 1}
variable {U W : PTm 2} {s : PeakPlan}
variable {T r : PTm 1} {g : PlaceRows}

theorem PeakPlan.Ready.cap (a : Ready M x p r J B s) :
    le (two * (J * s.Q r B)) (s.K * s.K * (s.X * s.Z r B)) ∈ theory M x := by
  ipra_derive [j := a.basis,h := a.left]
  exact le_congr (mul_assoc _ _ _) (mul_assoc _ _ _).eqSymm
    (mul_le_mul_right (s.Q r B) (le_trans j h))

theorem PeakPlan.Ready.recovery (a : Ready M x p r J B s) (h : g.recovers M x p n q (s.R r B)) :
    g.recovers M x p n q (s.X * s.Z r B) := by
  apply g.weaken_recovery h
  ipra_derive [m := a.multiple]
  exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ m)

/-- The auxiliary lower bound T may be chosen before any seed or
evaluation matrix is constructed. It holds at both scales. -/
theorem PeakPlan.choose_precision (p : OrderProgram) (J T : PTm 1)
    (hr : le two r ∈ theory M x) (b : le one B ∈ theory M x) :
    let s := choose p r J B T
    Ready M x p r J B s ∧ le T (s.R r B) ∈ theory M x ∧ le T (s.Q r B) ∈ theory M x := by
  have a := (choose_valid p r J B T).precision hr b
  exact ⟨a,ipra_fact [lo := choose_extra p r J B T,h := a.enough] => le_trans lo h,
    ipra_fact [lo := choose_extra p r J B T,h := a.full] => le_trans lo h⟩

#print axioms PeakPlan.Ready.cap
#print axioms PeakPlan.Ready.recovery
#print axioms PeakPlan.choose_precision

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
