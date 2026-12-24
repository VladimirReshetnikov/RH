import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePeaks
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScaleGrowth
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScaleContraction
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScalePrecision

/-! # Explicit integer parameters for the height tests -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open PlaceScale

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {K X Y Z H η : PTm 1}

/-- The lower scale is XZ. The common denominator is K times that
scale, giving normalized comparison constants 1/K and K. -/
def scaledPlaces (g : PTm 4) (K X Z η : PTm 1) : PlaceSizes :=
  ⟨g,K * (X * Z),X * Z,K * K * (X * Z),η⟩

/-- The height bounds are independent of Z and the height H of the full
product. Only the evaluation bounds need the additional precision. -/
def scaledPeaks (K X Y Z H : PTm 1) : PeakSchedule where
  A := seedCap K X Y
  B := mixedCap K Y
  C := inverseCap K
  T := rate K * Y
  J := lossCap K X Y
  P := X * Z * X * Y
  F := X * Z * seedCap K X Y
  L := K * K * Z
  W := X * Z
  H := H

theorem scaled_budget (g : PTm 4) (k : le one K ∈ theory M x)
    (e : le (unitSize p.d p.D p.e) K ∈ theory M x)
    (sep : le (PlaceScale.minimum K) X ∈ theory M x)
    (y : le one Y ∈ theory M x) (z : le one Z ∈ theory M x)
    (seed : le (η * seedCap K X Y) (X * Z * Z) ∈ theory M x)
    (whole : le (two * η * H) (X * Z * (X * Z)) ∈ theory M x) :
    PlaceBudget M x p (scaledPlaces g K X Z η) (scaledPeaks K X Y Z H) := by
  have err := ipra_fact [seed,sep] => le_trans seed (raise_error sep Z)
  exact {
    positive := ipra_fact [k,y] => mixed_pos k y
    gap := of_derivation .nil (gap K Y)
    max := of_derivation .nil (le_refl _)
    floor := ipra_fact [sep,e] => PlaceScale.floor (X * Z) Y sep e
    gain := ipra_fact [sep,y,err] => gain sep y err
    mix := ipra_fact [k,seed] => mixed k seed
    posW := ipra_fact [sep,z] => Common.one_le_mul _ _ (minimum_pos sep) z
    small := whole
    cost := ipra_fact [e] => cost (X * Z) e
    away := ipra_fact [k,sep,seed] => away k sep seed
    same := ipra_fact [k,sep,seed] => same k sep seed
    loss := of_derivation .nil (loss K X Y (X * Z))
  }

#print axioms scaled_budget

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
