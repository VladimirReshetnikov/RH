import IPRADerivations.Algebra.DividedPowers.SepticSquareLeading
import IPRADerivations.Foundations.MaximalContexts.Closure

/-! # A quartic action at a prime in a maximal theory

A single formula in the theory can justify the action in any finite
context containing it. This allows the prime to be a term. For a
prime numeral the action is already available at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Foundations.MaximalContexts
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (septicSquareClass septic_square_class_num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)

variable [Coefficients] {n : ℕ} {Ω : Set (Fm PTm n)} {p : PTm n}

def quarticTest (p b : PTm n) :=
  prime p ⋏ septicSquareClass p ⋏ neg (dvd p b) ⋏ septicLeading p (p*p) b

def QuarticPrime (Ω : Set (Fm PTm n)) (p : PTm n) : Prop :=
  ∃ φ ∈ Ω, ∀ Γ : List (Fm PTm n), (Γ ⊢[PRAAx] φ) →
    (Γ ⊢[PRAAx] prime p) ∧ (Γ ⊢[PRAAx] septicSquareClass p) ∧ QuarticAction Γ p

theorem QuarticPrime.primality (h : QuarticPrime Ω p) (max : Maximal Consistent Ω) :
    prime p ∈ Ω := by
  obtain ⟨φ,hφ,data⟩ := h
  have ctx := prepend hφ (show Uses Ω [] from by simp [Uses])
  exact close max ctx (data _ (item ctx 0)).1

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] [PackedMonicCoefficients]

theorem QuarticPrime.of_test {b : PTm n} (h : quarticTest p b ∈ Ω) : QuarticPrime Ω p :=
  ⟨_,h,fun _ t => ⟨t.andE₁,t.andE₂.andE₁,quartic_action_of_leading p b t.andE₁
    t.andE₂.andE₁ t.andE₂.andE₂.andE₁ t.andE₂.andE₂.andE₂⟩⟩

theorem QuarticPrime.numeral (max : Maximal Consistent Ω) {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    QuarticPrime Ω (num p₀) := by
  have nil : Uses Ω [] := by simp [Uses]
  exact ⟨_,close max nil (num_prime hp),fun _ h =>
    ⟨h,septic_square_class_num residue,septic_square_action_classes hp residue⟩⟩

#print axioms QuarticPrime.of_test
#print axioms QuarticPrime.numeral
#print axioms QuarticPrime.primality

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
