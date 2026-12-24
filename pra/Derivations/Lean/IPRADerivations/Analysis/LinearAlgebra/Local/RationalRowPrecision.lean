import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowComparison
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePrecision

/-! # One precision covers the errors of all row evaluations -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianL1 (norm1)
open PlaceScale (precision precision_pos minimum_pos)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q L K X Y H B : PTm 1}

/-- A basis error of Q B gives a height error coefficient of 4 Q B. -/
def rowPrecision (K X Y H B : PTm 1) := precision K X Y H (K * (two * two * B))

def PlaceRows.sizes (g : PlaceRows) (d K X Z B : PTm 1) :=
  scaledPlaces (norm1 (g.read d)) K X Z (two * two * (K * (X * Z) * B))

theorem PlaceRows.at_precision (g : PlaceRows)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (k : le one K ∈ theory M x) (e : le (unitSize p.d p.D p.e) K ∈ theory M x)
    (sep : le (PlaceScale.minimum K) X ∈ theory M x)
    (y : le one Y ∈ theory M x) (b : le one B ∈ theory M x) :
    let Z := rowPrecision K X Y H B
    let R := X * Z
    let Q := K * R
    le (two * L) (K * K * R) ∈ theory M x →
    g.tests M x p n q Q L (Q * B) → g.detects M x p n q R →
    PlaceComparison M x p n q (g.sizes p.d K X Z B) ∧
      PlaceBudget M x p (g.sizes p.d K X Z B) (scaledPeaks K X Y Z H) := by
  intro Z R Q cap tests low
  have hd : le one (two * two * B) ∈ theory M x := by
    ipra_derive [b]
    exact le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
      (Common.one_le_two_mul _ (Common.one_le_two_mul _ b))
  have z := ipra_fact [k,sep,y,hd] => precision_pos k sep y H (Common.one_le_mul _ _ k hd)
  have hr := ipra_fact [sep,z] => Common.one_le_mul _ _ (minimum_pos sep) z
  have hq := ipra_fact [k,hr] => Common.one_le_mul _ _ k hr
  have hu := ipra_fact [k,hr] => Common.one_le_mul _ _ (Common.one_le_mul _ _ k k) hr
  refine ⟨g.comparison ord hq hr hu cap tests low,?_⟩
  refine linear_budget (norm1 (g.read p.d)) k e sep y hd ?_
  change le (two * two * (Q * B)) (Q * (two * two * B)) ∈ theory M x
  ipra_derive []
  exact le_congr (.eqRefl _) (by ipra_ring) (le_refl _)

#print axioms PlaceRows.at_precision

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
