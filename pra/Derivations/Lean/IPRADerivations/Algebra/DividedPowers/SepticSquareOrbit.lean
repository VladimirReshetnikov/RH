import IPRADerivations.Algebra.DividedPowers.SepticInternalTests
import IPRADerivations.Algebra.NegativeSevenResidue
import IPRADerivations.Algebra.FiniteSeries.QuadraticOrbit

/-! # A separated Fourier root in the quartic algebra

The quartic parameter gives the internal square root needed for
an orbit of size p²−1. The construction works for every choice
of the parameter multiplier u and every positive precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (quarter_prime_bounds not_dvd_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree inert_square)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_le num_remainder)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_numeral noRoot_not_dvd)
open TableRing
open Coefficients MonicCoefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_orbit_at (p k s t u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (ns : Γ ⊢[PRAAx] noRoot p (num 7))
    (hk : Γ ⊢[PRAAx] le one k) :
    let D := inertDegree p
    let F := two*(two*D)
    let q := pw p k
    let δ := pred q * num 63
    let T := fourthRelation q p D s u δ
    ∃ Z : PTm n, Γ ⊢[PRAAx] orbitSeed p k F T t Z D := by
  intro D F q δ T
  have bounds := quarter_prime_bounds p hp mod4
  have three := not_dvd_of_lt (num_le (a := 1) (b := 3) (by decide)) bounds.andE₂
  have seven := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) ns
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := inert_degree p hp.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  let a := TableRing.monicFourthRoot p k D s t u δ
  have root := (septic_extension_tangent p k D s t u one hp hk hD bounds.andE₁ three seven).1
  obtain ⟨α, _, _, _, _, fixed, sq, _⟩ :=
    septic_internal_tests_at p k F T t one a hp mod4 ns hk (le_refl _) hF ht root
  exact quadratic_orbit p k F T t (num 7) α D hp hk hF ht ns (inert_square p hp) fixed sq

theorem septic_square_orbit {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (k s t u : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p := (num p₀ : PTm n)
    let D := inertDegree p
    let F := two*(two*D)
    let q := pw p k
    let δ := pred q * num 63
    let T := fourthRelation q p D s u δ
    ∃ Z : PTm n, Γ ⊢[PRAAx] orbitSeed p k F T t Z D := by
  haveI : Fact p₀.Prime := ⟨hp⟩
  obtain ⟨mod4,ns⟩ := nonsquare_neg_seven_one.mpr residue
  have h4 := num_remainder (Γ := Γ) p₀ 4 (by decide)
  rw [mod4] at h4
  exact septic_square_orbit_at (num p₀) k s t u (num_prime hp) h4
    (noRoot_numeral (c := 7) hp.pos (by simpa using ns)) hk

#print axioms septic_square_orbit_at
#print axioms septic_square_orbit

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
