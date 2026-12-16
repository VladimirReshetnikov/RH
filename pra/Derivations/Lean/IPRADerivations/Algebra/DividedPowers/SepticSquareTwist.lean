import IPRADerivations.Algebra.DividedPowers.SepticSquareParameter
import IPRADerivations.Algebra.DividedPowers.InternalQuadraticTwist
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # Integral twist at the quartic parameter

For every positive truncation order, the integral translated coordinate
and the theta twist live in the same algebra of width 4(p²−1). Choose
the inverse parameter b once for all orders. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (septicSquareClass septic_square_conditions_at)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open TableRing
open Coefficients MonicCoefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_twist (p : PTm n) (prime : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (action : QuarticAction Γ p) :
    let D := inertDegree p
    let F := two*(two*D)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (d s t : PTm n), (Γ ⊢[PRAAx] le one d) →
      let k := d+d
      let q := pw p k
      let u := pred q * primePowerInverse p k b
      let δ := pred q * num 63
      let T := fourthRelation q p D s u δ
      let a := TableRing.monicFourthRoot p k D s t u δ
      let X := fourthParameter q p D s t u δ
      ∃ β z g : PTm n,
        let h := quadraticWeight q F p β
        Γ ⊢[PRAAx] filteredParameterEquation p d F D T t a X ⋏
          (septicWeightEquation p k F T t a h ⋏ coeffScale q F one h ≐ h) ⋏
          squareIntegralTwist p k F T t d z g (curveSeries p k F T t X d a h) := by
  intro D F
  letI : UnitReduction := ⟨monic_unit_action⟩
  have tests := septic_square_conditions_at prime residue
  have mod4 := tests.andE₁
  have ns := tests.andE₂
  obtain ⟨b, hb, parameter⟩ := septic_square_parameter p prime residue action
  refine ⟨b, hb, ?_⟩
  intro d s t hd k q u δ T a X
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have root := septic_extension_root p k D s t u d prime mod4 ns hk hD
  obtain ⟨α, β, _, r, P, fixed, sq, slope, value, _, init, test⟩ :=
    septic_internal_tests_at p k F T t d a prime mod4 ns hk hd hF ht root
  have eq := parameter d s t hd
  have odd := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.quarter_prime_bounds p prime mod4).andE₁
  have step : Γ ⊢[PRAAx] le (succ d) k :=
    le_congr (succ_eq_add_one d).eqSymm (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  obtain ⟨z, g, twist⟩ := internal_quadratic_twist p k F T t X d a α (num 7) β r P
    prime hd step hF ht eq.andE₂ odd ns
    fixed sq slope init test
  exact ⟨β, z, g, .andI eq.andE₁ (.andI (.andI value (((slope.scale p).scale _).scale _).normalized) twist)⟩

#print axioms septic_square_twist

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
