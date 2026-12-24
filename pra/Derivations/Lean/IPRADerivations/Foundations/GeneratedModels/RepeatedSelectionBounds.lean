import IPRADerivations.Foundations.GeneratedModels.RepeatedSelection

/-! # Transporting estimates across a constant multiplicity

Only the source denominator is cancelled. The multiplicity and
the coefficients in either estimate can be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {U V S h : PTm 2} {I N z y n A B L : PTm 1}

theorem repeats.lower (r : repeats M x V U S h I N z y n)
    (bound : le (L * denominator V I z) (A * weight V zero I z) ∈ theory M x) :
    le (L * pw (denominator U N y) n) (A * pw (weight U S N y) n) ∈ theory M x := by
  ipra_derive [bound,eq := r.identity,pos := positive (D := M) (x := x) V I z]
  apply Common.mul_cancel_le pos
  refine le_congr (by ipra_ring) ?_ (mul_le_mul_right (pw (denominator U N y) n) bound)
  ipra_lc 𝔞 A * natEq eq

theorem repeats.upper (r : repeats M x V U S h I N z y n)
    (bound : le (weight V zero I z) (B * denominator V I z) ∈ theory M x) :
    le (pw (weight U S N y) n) (B * pw (denominator U N y) n) ∈ theory M x := by
  ipra_derive [bound,eq := r.identity,pos := positive (D := M) (x := x) V I z]
  apply Common.mul_cancel_le pos
  exact le_congr eq (by ipra_ring) (mul_le_mul_right (pw (denominator U N y) n) bound)

#print axioms repeats.lower
#print axioms repeats.upper

end LeanProofs.IPRA.Foundations.WeightedSelection
