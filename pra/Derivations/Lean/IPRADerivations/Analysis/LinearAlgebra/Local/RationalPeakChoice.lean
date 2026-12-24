import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakPlan

/-! # Choose the orbit scales without reference to a seed -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {r J B : PTm 1}
open PeakPlan

/-- T sets a floor on both the comparison constant and the
precision used to construct the rows. Choose c and m before X and H. -/
def PeakPlan.choose (p : OrderProgram) (r J B T : PTm 1) : PeakPlan :=
  let c := (one + unitSize p.d p.D p.e) + (two*J + peakConstant p J B) + T
  let m := (one + lowerCost p r c) + gapCost p r c * r
  let X := (PlaceScale.minimum (c*m) + gapCost p r c) + succ (c*c)
  let H := ((orbitHeight c r + pw X r) + (inverseRoom p r c B + errorRoom r c X B)) + T
  ⟨c,m,X,H⟩

/-- Follow just the path to the desired summand, without normalizing
the other terms (which may be large primitive recursive programs). -/
local syntax "ipra_summand" : tactic
local macro_rules
  | `(tactic| ipra_summand) =>
    `(tactic| first
      | exact le_refl _
      | (refine le_trans ?_ (le_add_right _ _); ipra_summand)
      | (refine le_trans ?_ (le_add_left _ _); ipra_summand))

theorem PeakPlan.choose_valid (p : OrderProgram) (r J B T : PTm 1) :
    Valid M x p r J B (choose p r J B T) := by
  constructor
  all_goals ipra_derive []
  all_goals ipra_summand

theorem PeakPlan.choose_extra (p : OrderProgram) (r J B T : PTm 1) :
    le T (choose p r J B T).H ∈ theory M x := by
  ipra_derive []
  exact le_add_left _ _

theorem PeakPlan.choose_comparison (p : OrderProgram) (r J B T : PTm 1) :
    le T (choose p r J B T).c ∈ theory M x := by
  ipra_derive []
  exact le_add_left _ _

#print axioms PeakPlan.choose_comparison
#print axioms PeakPlan.choose_valid
#print axioms PeakPlan.choose_extra

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
