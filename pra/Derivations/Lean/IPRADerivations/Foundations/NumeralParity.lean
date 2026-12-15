import IPRADerivations.Foundations.NumeralArithmetic
import Mathlib.Algebra.Ring.Parity

/-! # Odd numeral certificates in arbitrary iPRA contexts -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NumeralPrimes

open_ipra
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r : ℕ}

theorem num_odd (h : Odd p) : Γ ⊢[PRAAx] rem (num p : PTm n) two ≐ one := by
  have eq := num_remainder (Γ := Γ) p 2 (by decide)
  rw [Nat.odd_iff.mp h] at eq
  exact eq

theorem num_odd_of_square (degree : 2*r+1 = p*p) :
    Γ ⊢[PRAAx] rem (num p : PTm n) two ≐ one :=
  num_odd (Nat.odd_mul.mp (show Odd (p*p) from ⟨r, degree.symm⟩)).1

#print axioms num_odd
#print axioms num_odd_of_square

end LeanProofs.IPRA.Foundations.NumeralPrimes
