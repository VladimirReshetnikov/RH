import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Prime.Basic

/-! # Detect characteristic zero from a residue map

If p survives in a domain mapping to a ring of characteristic p,
every positive integer vanishing in the domain would yield a
smaller one by removing a factor of p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

theorem charZero_of_residue_map {R K : Type*} [CommRing R] [IsDomain R]
    [CommRing K] {p : ℕ} [CharP K p] (ρ : R →+* K)
    (hp : 1 < p) (nz : (p : R) ≠ 0) : CharZero R := by
  apply charZero_of_inj_zero
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases pos : n = 0
    · exact pos
    have div : p ∣ n := (CharP.cast_eq_zero_iff K p n).mp (by rw [← map_natCast ρ, hn, map_zero])
    obtain ⟨m, rfl⟩ := div
    rw [Nat.cast_mul] at hn
    have hm := (mul_eq_zero.mp hn).resolve_left nz
    have lt : m < p*m := by
      have positive : 0 < m := Nat.pos_of_ne_zero (fun h => pos (by rw [h, mul_zero]))
      simpa using Nat.mul_lt_mul_of_pos_right hp positive
    rw [ih m lt hm, mul_zero]

#print axioms charZero_of_residue_map

end LeanProofs.IPRA.Algebra
