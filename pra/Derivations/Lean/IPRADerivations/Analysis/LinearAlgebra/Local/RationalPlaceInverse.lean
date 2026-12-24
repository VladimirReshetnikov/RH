import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSizeProduct
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceInverse

/-! # Bounding the size of an inverse using a uniform lower bound at the places -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q v : PTm 1} {f : PlaceSizes}

theorem PlaceComparison.inverse_bound (h : PlaceComparison M x p n q f)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (a : UnitColumn M x p v)
    {W H C : PTm 1} (pos : le one W ∈ theory M x)
    (lo : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      le W (f.atCell i j v) ∈ theory M x)
    (hi : le (unitSize p.d p.D v) H ∈ theory M x)
    (small : le (two * f.η * H) (W * f.R) ∈ theory M x)
    (budget : le (two * two * f.Q * f.U * unitSize p.d p.D p.e) (W * f.R * C) ∈ theory M x) :
    le (unitSize p.d p.D (unitInverse p.E p.e p.d v)) C ∈ theory M x := by
  obtain ⟨b,inv⟩ := a.inverse ord
  obtain ⟨i,j,hi',hj,large⟩ := h.large b
  have size := (a.mul b ord).size_congr (UnitColumn.identity ord) inv
  ipra_derive [pos,r := h.lower,small,budget,hi,large,low := lo i j hi' hj,
    bound := h.factor_height ord a b hi' hj,size]
  apply PlaceEstimates.inverse_bound pos r small budget
  refine le_trans (le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (Common.mul_le_mul low large))
    (le_trans bound ?_)
  exact Common.add_le_add
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) size) (le_refl _))
    (mul_le_mul_right _ (mul_le_mul_left f.η hi))

#print axioms PlaceComparison.inverse_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
