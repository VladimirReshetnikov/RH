import IPRADerivations.Algebra.DividedPowers.ProjectedSpeedSquare
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OddPower

/-! # Multiplication by an inert prime for a fourth root of 63

The fourth root gives a speed `α` with `α² = −7` on the translated
coordinate (`septic_internal_tests_at`). Apply the vanishing criterion
`projected_prime_square_of_speed` with discriminant `δ = 7`. -/

set_option autoImplicit false
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (quarter_prime_bounds par_of_rem_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open TableRing OrdinaryRing

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
/-- Specialize the obstruction at a modulus greater than three. -/
theorem two_opposite (q : PTm n) (big : Γ ⊢[PRAAx] lt (num 3) q) :
    Γ ⊢[PRAAx] neg (dvd q (pred q + pred q * one)) := by
  have h : Γ ⊢[PRAAx] lt two q := le_of_lt (a := num 3) big
  exact two_opposite_odd q (le_of_lt h) h

/-- Multiplication by `p` vanishes below `p²` in the reduction modulo `p` of an algebra at
precision `p^k` containing a fourth root of `63`. -/
theorem projected_prime_square (p k D R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p (num 7))
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le one d) (hdk : Γ ⊢[PRAAx] lt d k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (root : constantTable (⟨pw p k,D,R,S,d,le_trans hp.andE₁ (le_base_pw hk),hD,hR⟩ : TableContext Γ) a ^ 4
      = 63)
    (size : Γ ⊢[PRAAx] le (p * p) (succ d)) :
    let U := residueRelation (pw p k) p D R
    let A := inst2 projectBody a (pairT p D)
    Γ ⊢[PRAAx] jetVanish p D (succ d) (scalarAction p D U zero d A p) (p * p) := by
  obtain ⟨α, _β, g, _t, _T, αfixk, sq, _, _, real, _, _⟩ :=
    septic_internal_tests_at p k D R S d a hp mod4 miss hk hd hD hR root
  have bounds := quarter_prime_bounds p hp mod4
  have big : Γ ⊢[PRAAx] lt two p := le_of_lt (a := num 3) bounds.andE₂
  exact projected_prime_square_of_speed p k D R S d a (num 7) α g hp
    (par_of_rem_two p bounds.andE₁) big miss hk hd hdk hD hR αfixk sq real size

#print axioms two_opposite
#print axioms projected_prime_square

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
