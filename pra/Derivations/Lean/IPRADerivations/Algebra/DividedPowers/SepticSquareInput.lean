import IPRADerivations.Algebra.DividedPowers.SepticSquareAction
import IPRADerivations.Algebra.DividedPowers.SepticInternalTests
import IPRADerivations.Algebra.DividedPowers.InternalQuadraticInput

/-! # The full parameter input for the three quartic residue classes

The monic algebra has width 4(p²−1). The coefficient test is
at row p². Both the signed action and the primitive symmetry
are realized in this one ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (septicSquareClass septic_square_conditions_at)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open Coefficients MonicCoefficients TableRing
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_motion (p : PTm n) (prime : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (action : QuarticAction Γ p) :
    let D := inertDegree p
    let F := two*(two*D)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (d s t u : PTm n), (Γ ⊢[PRAAx] le one d) →
      let k := d+d
      let q := pw p k
      let δ := pred q * num 63
      let T := fourthRelation q p D s u δ
      let a := monicFourthRoot p k D s t u δ
      ∃ E H : PTm n, Γ ⊢[PRAAx] filteredCurveInput p d F D T t a b E H := by
  intro D F
  have tests := septic_square_conditions_at prime residue
  have mod4 := tests.andE₁
  have ns := tests.andE₂
  obtain ⟨b, hb, act⟩ := action
  refine ⟨b, hb, ?_⟩
  intro d s t u hd k q δ T a
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have root := septic_extension_root p k D s t u d prime mod4 ns hk hD
  obtain ⟨α, _, g, _, _, fixed, sq, _, _, sym, _, _⟩ :=
    septic_internal_tests_at p k F T t d a prime mod4 ns hk hd hF ht root
  obtain ⟨f, action⟩ := act d s t u hd
  exact internal_quadratic_input p d F T t a b (num 7) α g f prime hd hF ht
    ns fixed sq sym action

theorem septic_square_input (p : PTm n) (prime : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (action : QuarticAction Γ p) :
    let D := inertDegree p
    let F := two*(two*D)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (d s t u : PTm n), (Γ ⊢[PRAAx] le one d) →
      let k := d+d
      let q := pw p k
      let δ := pred q * num 63
      let T := fourthRelation q p D s u δ
      let a := monicFourthRoot p k D s t u δ
      Γ ⊢[PRAAx] curveInputTest p d F D T t a (coeffScalar q F T t b) := by
  intro D F
  obtain ⟨b, hb, motion⟩ := septic_square_motion p prime residue action
  refine ⟨b, hb, ?_⟩
  intro d s t u hd
  obtain ⟨_, _, test⟩ := motion d s t u hd
  exact test.andE₁

#print axioms septic_square_motion
#print axioms septic_square_input

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
