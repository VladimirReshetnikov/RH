import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortPreimage

/-! # A unit with small image in an integral coordinate system -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalGaugeMinimum (competitor subst_competitor short_image_bound balanceBound)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {F C H : PTm 1}

def shortUnit {n : ℕ} (E e d D F : PTm n) := balancingUnit E e d D (competitor F d)

ipra_subst shortUnit

def unitCost (p : OrderProgram) (C : PTm 1) :=
  imageCost p p.d C (balanceBound p.d p.D p.e)

/-- For a square integral coordinate system the only dependence on F
in the estimate is through the budget H for its determinant. -/
theorem CoordinateAction.short_unit (a : CoordinateAction M x p.E F p.d p.d C)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (iF : integerRect F p.d p.d ∈ theory M x) (nz : le one (weight F p.d) ∈ theory M x)
    (budget : le (weight F p.d) (pw H p.d) ∈ theory M x) :
    let w := shortUnit p.E p.e p.d p.D F
    UnitColumn M x p w ∧ le (imageHeight F p.d p.d w) (unitCost p C * H) ∈ theory M x := by
  have s := ipra_fact [ord,iF,nz,budget] =>
    short_image_bound iF nz ord.andE₂.andE₂.andE₂.andE₂ budget
  obtain ⟨iv,rest⟩ := mem_and_iff.mp s
  obtain ⟨live,cap⟩ := mem_and_iff.mp rest
  obtain ⟨unit,small⟩ := a.image_unit ord iF iv live
  exact ⟨unit,ipra_fact [small,cap] => le_trans small (mul_le_mul_left (unitCost p C) cap)⟩

#print axioms CoordinateAction.short_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
