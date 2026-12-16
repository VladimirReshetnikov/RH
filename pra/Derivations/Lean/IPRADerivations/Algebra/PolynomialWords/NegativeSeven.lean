import IPRADerivations.Algebra.PolynomialWords.QuadraticProgression

/-! # The classes 5, 13 and 17 modulo 28 at an internal prime -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PolynomialWords

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_remainder num_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def septicSquareClass (p : PTm n) :=
  rem p (num 28) ≐ num 5 ⋎ (rem p (num 28) ≐ num 13 ⋎ rem p (num 28) ≐ num 17)

ipra_subst septicSquareClass [rem]

theorem septic_square_conditions_at {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) :
    Γ ⊢[PRAAx] rem p (num 4) ≐ one ⋏ noRoot p (num 7) := by
  have seven : Nat.Prime 7 := by decide
  have odd : Odd 7 := ⟨3, rfl⟩
  unfold septicSquareClass at residue
  ipra_cases residue as [five,other] with [hp]
  · exact noRoot_progression (r := 5) seven odd (by decide)
      (fun i hi => (show ∀ j : Fin 7, j.val*j.val % 7 ≠ 5 % 7 by decide) ⟨i,hi⟩) hp five
  ipra_cases other as [thirteen,seventeen] with [hp]
  · exact noRoot_progression (r := 13) seven odd (by decide)
      (fun i hi => (show ∀ j : Fin 7, j.val*j.val % 7 ≠ 13 % 7 by decide) ⟨i,hi⟩) hp thirteen
  exact noRoot_progression (r := 17) seven odd (by decide)
    (fun i hi => (show ∀ j : Fin 7, j.val*j.val % 7 ≠ 17 % 7 by decide) ⟨i,hi⟩) hp seventeen

theorem septic_square_class_num {p₀ : ℕ}
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    Γ ⊢[PRAAx] septicSquareClass (num p₀) := by
  have h := num_remainder (Γ := Γ) p₀ 28 (by decide)
  rcases residue with r | r | r <;> rw [r] at h
  · exact .orI₁ h
  · exact .orI₂ (.orI₁ h)
  · exact .orI₂ (.orI₂ h)

theorem septic_square_conditions {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    Γ ⊢[PRAAx] rem (num p₀) (num 4) ≐ one ⋏ noRoot (num p₀) (num 7) :=
  septic_square_conditions_at (num_prime hp) (septic_square_class_num residue)

#print axioms septic_square_conditions_at
#print axioms septic_square_conditions

end LeanProofs.IPRA.Algebra.PolynomialWords
