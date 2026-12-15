import IPRADerivations.Algebra.PrincipalLocalDomain

/-! # Unit tests in a local ring with prime field residue -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

variable {L : Type*} [CommRing L] [IsLocalRing L] {p : ℕ}

theorem prime_unit_of_distinct [Fact p.Prime] (π : L →+* ZMod p) {q : ℕ}
    (hq : q.Prime) (ne : p ≠ q) : IsUnit (q : L) := by
  apply unit_of_residue π
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hq]
  exact ne

theorem ne_two_of_nonsquare {x : ZMod p} (h : ¬ IsSquare x) : p ≠ 2 := by
  rintro rfl
  exact h ⟨x, (by decide : ∀ a : ZMod 2, a = a*a) x⟩

#print axioms prime_unit_of_distinct
#print axioms ne_two_of_nonsquare

end LeanProofs.IPRA.Algebra
