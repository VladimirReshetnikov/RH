import IPRADerivations.Algebra.RamifiedQuadraticBasis
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # Constructing the ramified quadratic ring over a normal domain -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra

open QuadraticAlgebra

abbrev RamifiedRoot (L : Type*) [CommRing L] (p : ℕ) :=
  QuadraticAlgebra L (-(p : L)) 0

namespace RamifiedRoot

variable {L : Type*} [CommRing L] {p : ℕ} {π : L →+* ZMod p}

theorem basis (kernel : ∀ x, π x = 0 → (p : L) ∣ x) :
    RamifiedQuadraticBasis π (algebraMap L (RamifiedRoot L p)) ω := by
  refine ⟨kernel, algebraMap_injective, ?_, ?_⟩
  · rw [sq, omega_mul_omega_eq_add, zero_smul, add_zero, _root_.Algebra.smul_def,
      map_neg, map_natCast, mul_one]
  · rintro ⟨a, b⟩
    exact ⟨a, b, by rw [mul_comm, ← _root_.Algebra.smul_def, ← mk_eq_add_smul_omega]⟩

theorem domain [IsDomain L] [CharZero L] [IsIntegrallyClosed L] (hp : p.Prime)
    (kernel : ∀ x, π x = 0 → (p : L) ∣ x) : IsDomain (RamifiedRoot L p) := by
  have zero (z : RamifiedRoot L p) (hz : norm z = 0) : z = 0 := by
    rw [norm_def, zero_mul, zero_mul, add_zero, sub_eq_zero] at hz
    have eq : z.re ^ 2 = z.im ^ 2 * -(p : L) := by
      rw [sq, hz, sq, mul_assoc, mul_comm]
    obtain ⟨hr, hi⟩ := RamifiedQuadraticBasis.norm_zero hp kernel eq
    ext <;> assumption
  haveI : NoZeroDivisors (RamifiedRoot L p) := by
    constructor
    intro x y h
    have hn := congrArg norm h
    rw [map_mul, norm_zero] at hn
    exact (mul_eq_zero.mp hn).imp (zero x) (zero y)
  exact NoZeroDivisors.to_isDomain _

#print axioms basis
#print axioms domain

end RamifiedRoot
end LeanProofs.IPRA.Algebra
