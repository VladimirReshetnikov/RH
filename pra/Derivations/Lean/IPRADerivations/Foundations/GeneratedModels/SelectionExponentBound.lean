import IPRADerivations.Foundations.GeneratedModels.SelectionOverflow
import IPRADerivations.Foundations.RatioExponentBound

/-! # Bounding the exponent of the target product

A projection with at most d copies gives a lower bound on the d-th
power of the target ratio. One large enough cutoff then rules out
a larger exponent in its upper estimate. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {N I d : PTm 1} {U V W S g : PTm 2} {A B L r : PTm 1}

theorem Projects.lower (p : Projects M x V W U S g I N d)
    (lo : le (L * denominator V I (var 0)) (A * weight V W I (var 0)) ∈ theory M x) :
    le (L * pw (denominator U N (var 0)) d) (A * pw (weight U S N (var 0)) d) ∈ theory M x := by
  ipra_derive [lo,rows := p.bound,pos := positive (D := M) (x := x) V I (var 0)]
  apply Common.mul_cancel_le pos
  ipra_le! with [lo,rows]

theorem Projects.exponent_le (p : Projects M x V W U S g I N d)
    (cut : lt (A * pw (A * B) d) L ∈ theory M x)
    (lo : le (L * denominator V I (var 0)) (A * weight V W I (var 0)) ∈ theory M x)
    (hi : le (pw (weight U S N (var 0)) r)
      (B * L * pw (denominator U N (var 0)) r) ∈ theory M x) :
    le r d ∈ theory M x := by
  ipra_derive [cut,hi,low := p.lower lo,pos := positive (D := M) (x := x) U N (var 0),
    grow := denominator_le (D := M) (x := x) U S N (var 0)]
  exact RatioExponentBound.exponent_le pos grow cut low hi

#print axioms Projects.lower
#print axioms Projects.exponent_le

end LeanProofs.IPRA.Foundations.WeightedSelection
