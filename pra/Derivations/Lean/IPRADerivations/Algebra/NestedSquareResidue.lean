import IPRADerivations.Algebra.FourthPowerResidue
import IPRADerivations.Algebra.SimpleResidueRoot
import IPRADerivations.Algebra.PrincipalLocalDomain

/-! # Lifting two nested square roots to a simple local domain

If −1 and −b are nonsquares, b is a square. For a nonzero
scale u we can choose a sign of √b so that u√b is itself a
square. Lift the resulting fourth root, then recover √b. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.SimpleResiduePresentation

variable {p : ℕ} [Fact p.Prime]

theorem nested_square {b u : ℤ} (mod4 : p % 4 = 3)
    (ns : ¬ IsSquare (-(b : ZMod p))) (unit : (u : ZMod p) ≠ 0) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : CharZero L) (_ : IsLocalRing L)
      (π : L →+* ZMod p) (v k : L), k^2 = b ∧ v^2 = u*k ∧
        Nonempty (SimpleResiduePresentation π) := by
  have sign : ¬ IsSquare (-1 : ZMod p) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h mod4
  have nb : (b : ZMod p) ≠ 0 := by
    intro h
    apply ns
    rw [h, neg_zero]
    exact ⟨0, by simp⟩
  have square : IsSquare ((u : ZMod p)^2 * b) :=
    (show IsSquare ((u : ZMod p)^2) from ⟨_, pow_two _⟩).mul (square_of_neg_nonsquare sign ns)
  obtain ⟨a, root⟩ := fourth_root_of_square sign square
  have nz : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at root
    exact mul_ne_zero (pow_ne_zero 2 unit) nb root.symm
  have order : ((4 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro d
    have small := Nat.le_of_dvd (by decide : 0 < 4) d
    have : p = 3 := by omega
    subst p
    exact (by decide : ¬3 ∣ 4) d
  obtain ⟨L, r, d, c, l, π, v, _, eq, model⟩ := local_power_root (b := u^2*b)
    (by rw [root, Int.cast_mul, Int.cast_pow]) nz order
  rw [Int.cast_mul, Int.cast_pow] at eq
  have hu : IsUnit (u : L) := unit_of_residue π _ (by rw [map_intCast]; exact unit)
  obtain ⟨k, hk⟩ := (hu.dvd : (u : L) ∣ v^2)
  refine ⟨L, r, d, c, l, π, v, k, ?_, hk, model⟩
  apply mul_left_cancel₀ (hu.pow 2).ne_zero
  rw [← mul_pow, ← hk, ← pow_mul]
  exact eq

#print axioms nested_square

end LeanProofs.IPRA.Algebra.SimpleResiduePresentation
