import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSizes

/-! # Convert product evaluations into height comparisons -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q : PTm 1} {f : PlaceSizes}
variable {i j k l v w : PTm 1}

theorem PlaceComparison.product_height (h : PlaceComparison M x p n q f)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w) :
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      le (f.Q * f.R * unitSize p.d p.D (algMul p.E p.d v w))
        (two * f.atCell i j v * f.atCell i j w + f.η * unitSize p.d p.D v * unitSize p.d p.D w)
        ∈ theory M x := by
  obtain ⟨i,j,hi,hj,lo⟩ := h.large (a.mul b ord)
  refine ⟨i,j,hi,hj,?_⟩
  ipra_derive [lo,hi := h.product a b hi hj]
  exact le_trans (le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (mul_le_mul_left f.Q lo)) hi

theorem PlaceComparison.factor_height (h : PlaceComparison M x p n q f)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    le (f.atCell i j v * f.atCell i j w)
      (two * f.Q * f.U * unitSize p.d p.D (algMul p.E p.d v w) +
        f.η * unitSize p.d p.D v * unitSize p.d p.D w) ∈ theory M x := by
  ipra_derive [lo := h.factors a b hi hj,hi := h.small (a.mul b ord) hi hj]
  exact le_trans lo (add_le_add_right _
    (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left (two * f.Q) hi)))

theorem PlaceComparison.size_le (h : PlaceComparison M x p n q f)
    (a : UnitColumn M x p v) {F A : PTm 1}
    (cap : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
      le (f.atCell i j v) F ∈ theory M x)
    (budget : le F (f.R * A) ∈ theory M x) :
    le (unitSize p.d p.D v) A ∈ theory M x := by
  obtain ⟨i,j,hi,hj,lo⟩ := h.large a
  ipra_derive [lo,hi := cap i j hi hj,budget,r := h.lower]
  exact Common.mul_cancel_le r (le_trans lo (le_trans hi budget))

#print axioms PlaceComparison.product_height
#print axioms PlaceComparison.factor_height
#print axioms PlaceComparison.size_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
