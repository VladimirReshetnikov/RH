import IPRADerivations.Algebra.DividedPowers.ProjectedScalarAction
import IPRADerivations.Algebra.DividedPowers.ScalarActionPrefix
import IPRADerivations.Algebra.DividedPowers.SepticSquareAction
import IPRADerivations.Algebra.DividedPowers.ConstantPowerTest

/-! # A width-four calculation sufficient for the quartic action

The multiplication polynomial is computed in the residue algebra
with generator A satisfying A⁴ = 63. Neither the large monic
presentation nor the precision 2d enters the leading-row test. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot septicSquareClass septic_square_conditions_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree inert_square)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.PTm (num)
open Coefficients MonicCoefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def septicLeading (p d b : PTm n) :=
  scalarLeading p (num 4) (weightedRoot p (num 63) one) zero d (basis p (num 4) one) p (p*p) b

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] [PackedMonicCoefficients]

theorem quartic_action_of_leading (p b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hb : Γ ⊢[PRAAx] neg (dvd p b))
    (lead : Γ ⊢[PRAAx] septicLeading p (p*p) b) :
    QuarticAction Γ p := by
  unfold QuarticAction
  intro D F
  refine ⟨b,hb,?_⟩
  intro d s t u hd k q δ T U a
  have tests := septic_square_conditions_at hp residue
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := inert_degree p hp.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  let c : TableContext Γ := ⟨q,F,T,t,d,hq,hF,ht⟩
  have root := septic_extension_root p k D s t u d hp tests.andE₁ tests.andE₂ hk hD
  have power := constant_power_natural c a 4 63 hd (by simpa using root)
  refine ⟨_, projected_action_of_leading p k F T t d a D b (num 4) (num 63) hp hk hF ht hd
    (num_le (a := 2) (b := 4) (by decide)) power ?_⟩
  ipra_rw [inert_square p hp] using [subst_scalarLeading]
  have four := num_le (Γ := Γ) (a := 1) (b := 4) (by decide)
  exact scalar_leading_extend _ _ _ _ d _ _ _ _ hp.andE₁ four
    (PolynomialWords.weighted_root_lt _ _ _ _ (le_trans Common.one_le_two hp.andE₁) four) lead

#print axioms quartic_action_of_leading

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
