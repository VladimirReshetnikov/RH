import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceProducts
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceExpansion

/-! # Expansion at a place where both evaluations are large -/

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
variable {P T A : PTm 1}

theorem PlaceComparison.first_size (h : PlaceComparison M x p n q f)
    (a : UnitColumn M x p v) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (large : le P (f.atCell i j v) ∈ theory M x)
    (floor : le (f.U * T * unitSize p.d p.D p.e) P ∈ theory M x) :
    le (T * unitSize p.d p.D p.e) (unitSize p.d p.D v) ∈ theory M x := by
  ipra_derive [large,floor,small := h.small a hi hj,hu := h.upper]
  exact Common.mul_cancel_le hu
    (le_congr (mul_assoc _ _ _) (.eqRefl _) (le_trans floor (le_trans large small)))

theorem PlaceComparison.expand_at (h : PlaceComparison M x p n q f)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (cap : le (unitSize p.d p.D v) A ∈ theory M x)
    (large : le P (f.atCell i j v) ∈ theory M x)
    (low : le (f.R * unitSize p.d p.D w) (f.atCell i j w) ∈ theory M x)
    (gain : le (two * f.Q * f.U * T + f.η * A) (P * f.R) ∈ theory M x) :
    le (T * unitSize p.d p.D w) (unitSize p.d p.D (algMul p.E p.d v w)) ∈ theory M x := by
  ipra_derive [cap,large,low,gain,hq := h.scale,hu := h.upper,e := h.factor_height ord a b hi hj]
  apply PlaceEstimates.expand hq hu gain
  have lo := le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (Common.mul_le_mul large low)
  exact le_trans lo (le_trans e
    (add_le_add_left _ (mul_le_mul_right _ (mul_le_mul_left f.η cap))))

#print axioms PlaceComparison.first_size
#print axioms PlaceComparison.expand_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
