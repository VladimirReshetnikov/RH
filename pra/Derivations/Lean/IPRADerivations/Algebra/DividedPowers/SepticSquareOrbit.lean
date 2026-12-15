import IPRADerivations.Algebra.DividedPowers.SepticSquareTwist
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
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree inert_square)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot_numeral)
open TableRing
open Coefficients MonicCoefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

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
  intro p D F q δ T
  haveI : Fact p₀.Prime := ⟨hp⟩
  letI : UnitReduction := ⟨monic_unit_action⟩
  obtain ⟨mod4, ns⟩ := nonsquare_neg_seven_one.mpr residue
  have prime := num_prime (Γ := Γ) hp
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  let a := TableRing.monicFourthRoot p k D s t u δ
  have root := septic_extension_root hp residue k D s t u one hk hD
  obtain ⟨α, _, _, _, _, fixed, sq, _⟩ :=
    septic_internal_tests hp mod4 ns k F T t one a hk (le_refl _) hF ht root
  exact quadratic_orbit p k F T t (num 7) α D prime hk hF ht
    (noRoot_numeral (c := 7) hp.pos (by simpa using ns)) (inert_square p prime) fixed sq

#print axioms septic_square_orbit

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
