import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableUnit
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MultiplicationEulerWeight

/-! # Label permutations on the class addresses

The action is defined on all addresses so the unused part of the
table also has labels in range. The compatibility law for a factor
is needed only on active classes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalPermutationMatrix (fixesAll)
open RationalPermutationSum (permutes)
open LeanProofs.IPRA.Foundations

structure LabelAction (b : ClassTable) (M : PRAModel) (x : M.V)
    (W : PTm 2) (N J r : PTm 1) (act : PTm 3) : Prop where
  range : ∀ i j, lt j r ∈ theory M x → lt (inst3 act i j (var 0)) r ∈ theory M x
  unit : ∀ j, lt j r ∈ theory M x → (inst3 act b.principal j (var 0) ≐ j) ∈ theory M x
  factors : ∀ t, lt t J ∈ theory M x → ∃ (p back : PTm 2) (z : PTm 1),
    permutes p back r z ∈ theory M x ∧ b.Acts M x t r act p z ∧
    (lt t N ∈ theory M x → WeightedSelection.selected M x W t (var 0) → fixesAll p r z ∈ theory M x)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N J r l j : PTm 1}
  {g W : PTm 2} {act : PTm 3}

theorem LabelAction.row_range (action : b.LabelAction M x W N J r act) (l : PTm 1)
    (hj : lt j r ∈ theory M x) :
    lt (inst3 (tableLabels b.E b.e b.d b.D b.v act) l j (var 0)) r ∈ theory M x := by
  rw [tableLabels_at]
  exact action.range _ _ hj

theorem LabelAction.fixes (action : b.LabelAction M x W N J r act)
    (h : b.Valid M x J) (hv : le one b.v ∈ theory M x) (hj : lt j r ∈ theory M x) :
    (inst3 (tableLabels b.E b.e b.d b.D b.v act) zero j (var 0) ≐ j) ∈ theory M x :=
  h.unit_action hv (action.unit j hj)

#print axioms LabelAction.row_range
#print axioms LabelAction.fixes

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
