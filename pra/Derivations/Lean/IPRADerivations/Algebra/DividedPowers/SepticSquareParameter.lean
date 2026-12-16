import IPRADerivations.Algebra.DividedPowers.SepticSquareInput
import IPRADerivations.Algebra.DividedPowers.FilteredParameter
import IPRADerivations.Algebra.FiniteSeries.FourthPowerParameter

/-! # Weighted parameter in the three quartic residue classes

Choose b before d. The integral parameter is computed at Z⁴ − 63
in the full monic algebra of width 4(p²−1). The resulting equation
holds modulo p^(2d) with an explicit correction pW. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (septicSquareClass septic_square_conditions_at)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open Coefficients MonicCoefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_parameter (p : PTm n) (prime : Γ ⊢[PRAAx] prime p)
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
      Γ ⊢[PRAAx] filteredParameterEquation p d F D T t a X ⋏
        indexDivisible p F (succ d)
          (jetRescale q F T t (succ d) X (translatedCoordinate p k F T t d a)) := by
  intro D F
  obtain ⟨b,hb,motion⟩ := septic_square_motion p prime residue action
  refine ⟨b, hb, ?_⟩
  intro d s t hd k q u δ T a X
  have hq := le_trans prime.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  obtain ⟨E,H,act⟩ := motion d s t u hd
  have eq := filtered_parameter_equation p d F D T t a X b E H prime hd hF ht hD hb
    (fourth_parameter_power q p D s t u δ hq hD) act
  exact .andI eq (filtered_parameter_index _ _ _ _ _ _ _ _ _ _ _ prime hd hF ht act eq)

#print axioms septic_square_parameter

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
