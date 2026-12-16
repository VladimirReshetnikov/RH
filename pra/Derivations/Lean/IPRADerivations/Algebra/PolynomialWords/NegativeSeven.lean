import IPRADerivations.Algebra.PolynomialWords.QuadraticNumeral
import IPRADerivations.Algebra.NegativeSevenResidue
import IPRADerivations.Foundations.NumeralParity

/-! # The classes 5, 13 and 17 modulo 28 at a numeral prime -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_conditions {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    Γ ⊢[PRAAx] rem (num p₀) (num 4) ≐ one ⋏ noRoot (num p₀) (num 7) := by
  haveI : Fact p₀.Prime := ⟨hp⟩
  obtain ⟨mod4,ns⟩ := nonsquare_neg_seven_one.mpr residue
  have h4 := num_remainder (Γ := Γ) p₀ 4 (by decide)
  rw [mod4] at h4
  exact .andI h4 (noRoot_numeral (c := 7) hp.pos (by simpa using ns))

#print axioms septic_square_conditions

end LeanProofs.IPRA.Algebra.PolynomialWords
