import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSchedule

/-! # An explicit precision for evaluations with linear rounding error -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlaceScale

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {K X Y Z H η : PTm 1}
variable {t D : PTm 1}

/-- For a defect bounded by the lower scale times t, the height of
the full product need only enter the choice of precision. -/
theorem precision_budget (g : PTm 4) (k : le one K ∈ theory M x)
    (e : le (unitSize p.d p.D p.e) K ∈ theory M x)
    (sep : le (PlaceScale.minimum K) X ∈ theory M x)
    (y : le one Y ∈ theory M x) (ht : le one t ∈ theory M x)
    (err : le η (X * precision K X Y H t * t) ∈ theory M x) :
    PlaceBudget M x p (scaledPlaces g K X (precision K X Y H t) η)
      (scaledPeaks K X Y (precision K X Y H t) H) := by
  have z := ipra_fact [k,sep,y,ht] => precision_pos k sep y H ht
  refine scaled_budget g k e sep y z ?_ ?_
  · exact ipra_fact [err] => seed_error err K X Y H
  · exact ipra_fact [err,sep] =>
      le_trans (whole_error err K X Y H) (raise_error sep (precision K X Y H t))

/-- In particular a rounding error at most D times the common
denominator is covered by taking the multiplier K D. -/
theorem linear_budget (g : PTm 4) (k : le one K ∈ theory M x)
    (e : le (unitSize p.d p.D p.e) K ∈ theory M x)
    (sep : le (PlaceScale.minimum K) X ∈ theory M x)
    (y : le one Y ∈ theory M x) (hd : le one D ∈ theory M x)
    (err : le η (K * (X * precision K X Y H (K * D)) * D) ∈ theory M x) :
    PlaceBudget M x p (scaledPlaces g K X (precision K X Y H (K * D)) η)
      (scaledPeaks K X Y (precision K X Y H (K * D)) H) := by
  refine precision_budget g k e sep y (ipra_fact [k,hd] => Common.one_le_mul _ _ k hd) ?_
  ipra_derive [err]
  exact le_congr (.eqRefl _) (by ipra_ring) err

#print axioms precision_budget
#print axioms linear_budget

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
