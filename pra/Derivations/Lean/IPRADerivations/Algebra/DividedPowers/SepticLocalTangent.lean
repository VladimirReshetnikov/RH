import IPRADerivations.Algebra.NestedSquareResidue
import IPRADerivations.Algebra.DividedPowers.SepticTangent

/-! # Local degree-seven coordinate from the residue conditions alone -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

open Polynomial

theorem septic_local_tangent {p₀ : ℕ} (hp : p₀.Prime) (large : 3 < p₀) (mod4 : p₀ % 4 = 3)
    (ns : ¬ IsSquare (-7 : ZMod p₀)) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L) (_ : IsLocalRing L)
      (π : L →+* ZMod p₀) (v k : L), Nonempty (SimpleResiduePresentation π) ∧
      (π v)^4 ≠ 64 ∧ TangentCoordinate v (-7) (septicA (C k) X) (septicP (C k) X) 3 := by
  haveI : Fact p₀.Prime := ⟨hp⟩
  have unit : ((3 : ℕ) : ZMod p₀) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) large
  obtain ⟨L, ringL, domainL, charL, localL, π, v, k, hk, hv, ⟨model⟩⟩ :=
    SimpleResiduePresentation.nested_square (b := 7) (u := 3) mod4
      (by norm_num; exact ns) (by norm_num at unit ⊢; exact unit)
  norm_num at hk hv
  have smooth : (π v)^4 ≠ 64 := by
    have eq : v^4 = 63 := by
      rw [show v^4 = (v^2)^2 by ring, hv, mul_pow, hk]
      ring
    rw [← map_pow, eq, map_ofNat]
    intro h
    have bad : (1 : ZMod p₀) = 0 := by linear_combination -h
    exact one_ne_zero bad
  exact ⟨L, ringL, domainL, charL, localL, π, v, k, ⟨model⟩, smooth, septic_tangent v k hk hv⟩

#print axioms septic_local_tangent

end LeanProofs.IPRA.Algebra.DividedPowers.RationalMap
