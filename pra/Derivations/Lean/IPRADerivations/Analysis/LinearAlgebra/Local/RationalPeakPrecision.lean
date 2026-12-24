import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakPlan
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePrecisionPadding
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceScaleTail

/-! # The chosen precision supports both recovery scales -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PeakPlan

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {r J B : PTm 1}
variable {s : PeakPlan}

/-- The two recovery scales have the same denominator, and both
multiplicative error terms fit at the specified precision. -/
structure PeakPlan.Ready (M : PRAModel) (x : M.V) (p : OrderProgram) (r J B : PTm 1)
    (s : PeakPlan) : Prop extends Valid M x p r J B s where
  count : le one r ∈ theory M x
  scale : le one s.X ∈ theory M x
  growth : le one (s.Y r) ∈ theory M x
  tail : (pw s.X (pred r) ≐ s.X * s.Y r) ∈ theory M x
  base : le one B ∈ theory M x
  key : le one s.K ∈ theory M x
  left : le s.c s.K ∈ theory M x
  right : le s.m s.K ∈ theory M x
  denom : le one (s.Q r B) ∈ theory M x
  eq : (s.Q r B ≐ s.c * s.R r B) ∈ theory M x
  enough : le s.H (s.R r B) ∈ theory M x
  full : le s.H (s.Q r B) ∈ theory M x
  separation : lt (peakConstant p J B * s.Q r B) (s.X * s.R r B) ∈ theory M x

theorem PeakPlan.Valid.precision (v : Valid M x p r J B s)
    (hr : le two r ∈ theory M x) (b : le one B ∈ theory M x) :
    Ready M x p r J B s := by
  have hx := ipra_fact [m := v.minimum] => PlaceScale.minimum_pos m
  have hk := ipra_fact [a := v.pos,m := v.multiple] => Common.one_le_mul _ _ a m
  have z : le s.H (s.Z r B) ∈ theory M x :=
    ipra_fact [hk,b] => PlaceScale.padding s.K s.X (s.Y r) hk b
  have full := ipra_fact [hk,hx,z] => PlaceScale.widen hk hx z
  have enough := ipra_fact [m := v.multiple,hx,z] => PlaceScale.widen m hx z
  have hp := ipra_fact [hx,h := v.power] => le_trans (pw_one_le hx _) h
  have eq : (s.Q r B ≐ s.c * s.R r B) ∈ theory M x := by
    ipra_derive []
    exact mul_assoc _ _ _
  refine ⟨v,?_,hx,?_,?_,b,hk,?_,?_,?_,eq,enough,full,?_⟩
  · ipra_derive [hr]
    exact le_trans (le_succ_self one) hr
  · exact ipra_fact [hx] => pw_one_le hx _
  · exact ipra_fact [hr] => PlaceScale.tail s.X hr
  · ipra_derive [m := v.multiple]
    exact le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left s.c m)
  · ipra_derive [c := v.pos]
    exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right s.m c)
  · exact ipra_fact [hp,full] => le_trans hp full
  · ipra_derive [hc := v.strict,eq,seed := v.seed,hp,enough]
    exact PlaceScale.separate hc (le_trans hp enough) eq (mul_le_mul_right _ seed)

#print axioms PeakPlan.Valid.precision

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
