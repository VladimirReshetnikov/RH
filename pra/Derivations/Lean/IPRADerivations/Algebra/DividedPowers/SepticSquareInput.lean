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
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot_numeral)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open Coefficients MonicCoefficients TableRing
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_motion {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    let p := (num p₀ : PTm n)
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
  intro p D F
  haveI : Fact p₀.Prime := ⟨hp⟩
  obtain ⟨mod4, ns⟩ := nonsquare_neg_seven_one.mpr residue
  obtain ⟨b, hb, act⟩ := septic_square_action_classes (Γ := Γ) hp residue
  refine ⟨b, hb, ?_⟩
  intro d s t u hd k q δ T a
  have prime := num_prime (Γ := Γ) hp
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have root := septic_extension_root hp residue k D s t u d hk hD
  obtain ⟨α, _, g, _, _, fixed, sq, _, _, sym, _, _⟩ :=
    septic_internal_tests hp mod4 ns k F T t d a hk hd hF ht root
  obtain ⟨f, action⟩ := act k d s t u hk hd
  exact internal_quadratic_input p d F T t a b (num 7) α g f prime hd hF ht
    (noRoot_numeral (c := 7) hp.pos (by simpa using ns)) fixed sq sym action

theorem septic_square_input {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    let p := (num p₀ : PTm n)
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
  intro p D F
  obtain ⟨b, hb, motion⟩ := septic_square_motion (Γ := Γ) hp residue
  refine ⟨b, hb, ?_⟩
  intro d s t u hd
  obtain ⟨_, _, test⟩ := motion d s t u hd
  exact test.andE₁

#print axioms septic_square_motion
#print axioms septic_square_input

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
