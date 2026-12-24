import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitPeaks

/-! # Coefficients shared by both comparisons at one precision -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlacePrefix (coefficient)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {r J B : PTm 1}

/-- The product uses constant c at recovery scale mXZ. The final
height tests use constant K = cm at the smaller recovery scale XZ.
The two comparisons have the same denominator KXZ. -/
structure PeakPlan where
  c : PTm 1
  m : PTm 1
  X : PTm 1
  H : PTm 1

namespace PeakPlan

def K (s : PeakPlan) := s.c * s.m
def Y (s : PeakPlan) (r : PTm 1) := pw s.X (pred (pred r))
def Z (s : PeakPlan) (r B : PTm 1) := rowPrecision s.K s.X (s.Y r) s.H B
def R (s : PeakPlan) (r B : PTm 1) := s.m * (s.X * s.Z r B)
def Q (s : PeakPlan) (r B : PTm 1) := s.K * (s.X * s.Z r B)

def lowerCost (p : OrderProgram) (r c : PTm 1) := productFactor p (orbitHeight c r) c
def gapCost (p : OrderProgram) (r c : PTm 1) := two * lowerCost p r c * coefficient c r
def inverseRoom (p : OrderProgram) (r c B : PTm 1) :=
  two * (two*two*B) * orbitHeight c r * inverseCost p (orbitHeight c r)
def errorRoom (r c X B : PTm 1) :=
  pw X r * (two*two*B) * c * pw (c*c*pw X (pred r)) r

/-- No inequality on evaluation rows or on a seed is involved here. -/
structure Valid (M : PRAModel) (x : M.V) (p : OrderProgram) (r J B : PTm 1)
    (s : PeakPlan) : Prop where
  pos : le one s.c ∈ theory M x
  identity : le (unitSize p.d p.D p.e) s.c ∈ theory M x
  basis : le (two*J) s.c ∈ theory M x
  seed : le (peakConstant p J B) s.c ∈ theory M x
  multiple : le one s.m ∈ theory M x
  whole : le (lowerCost p r s.c) s.m ∈ theory M x
  high : le (gapCost p r s.c * r) s.m ∈ theory M x
  minimum : le (PlaceScale.minimum s.K) s.X ∈ theory M x
  gap : le (gapCost p r s.c) s.X ∈ theory M x
  strict : lt (s.c*s.c) s.X ∈ theory M x
  height : le (orbitHeight s.c r) s.H ∈ theory M x
  power : le (pw s.X r) s.H ∈ theory M x
  inverse : le (inverseRoom p r s.c B) s.H ∈ theory M x
  error : le (errorRoom r s.c s.X B) s.H ∈ theory M x

end PeakPlan



end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
