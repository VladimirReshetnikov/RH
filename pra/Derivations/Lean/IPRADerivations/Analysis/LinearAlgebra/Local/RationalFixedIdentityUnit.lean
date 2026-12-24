import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitChoices

/-! # The identity is a fixed unit, so the tag bound is positive -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n h m : PTm 1} {T : PTm 2} {W : PTm 3}

theorem PeriodicAction.identity_fixed (t : PeriodicAction M x p S n) :
    FixedUnit M x p S p.e := by
  refine ⟨?_,?_,t.unit⟩
  · ipra_derive [ord := t.source]
    exact ord.andE₂.andE₂.andE₁
  · ipra_derive [ord := t.source]
    exact norm_unit ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁

theorem PeriodicAction.tag_positive (t : PeriodicAction M x p S n)
    (u : UnitChoices M x p S n h m T W) : le one h ∈ theory M x :=
  u.positive t.identity_fixed

#print axioms PeriodicAction.identity_fixed
#print axioms PeriodicAction.tag_positive

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
