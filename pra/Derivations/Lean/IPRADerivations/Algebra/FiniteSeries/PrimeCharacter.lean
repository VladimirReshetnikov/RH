import IPRADerivations.Algebra.FiniteSeries.TwistPrecision
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter

/-! # Compute the rescaling coefficient and exponent from one scalar unit

For p ≥ 3 and a nonzero residue a use its Teichmüller representative
as z and lift a^(p−3) at the larger series precision for the twist. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (teichmullerPower subst_teichmullerPower teichmuller_period teichmuller_character
  prime_not_dvd_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def primeLift (p k F R S a : PTm n) :=
  coeffScalar (pw p k) F R S (teichmullerPower p k a)
omit [Coefficients] in
ipra_subst primeLift [subst_coeffScalar,pw,subst_teichmullerPower]

def inverseWeight (p a : PTm n) := pw a (pred (pred (pred p)))
omit [Coefficients] in
ipra_subst inverseWeight [pw]

variable [ModularCoefficients]

theorem prime_lift_period (p k F R S a e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] neg (dvd p a)) :
    Γ ⊢[PRAAx] coeffPower (pw p k) F R S (primeLift p k F R S a) (pred (pw p e)) ≐
      coeffUnit (pw p k) F R S := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  exact (coeff_scalar_power _ _ _ _ _ _ hq hF hR).eqTrans
    (coeff_scalar_of_one _ _ _ _ _ hq hF hR (teichmuller_period _ _ _ _ hp hk ha))

theorem prime_lift_character (p k F R S a d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (ha : Γ ⊢[PRAAx] neg (dvd p a)) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S (primeLift p k F R S a) (succ p))
      (coeffScalar q F R S (twistExponent p k d (inverseWeight p a))) ≐ coeffUnit q F R S := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hg : Γ ⊢[PRAAx] neg (dvd p (inverseWeight p a)) := prime_not_dvd_power _ _ _ hp ha
  have eq := (twist_exponent_reduce p k d _ hp hk hg).eqTrans
    (Euler.rem_rem hq (teichmullerPower p k (inverseWeight p a))).eqSymm
  refine (mul_pair_congr _ _ _ _ (.eqRefl _)
    (coeff_scalar_congr _ _ _ _ _ _ (le_trans Common.one_le_two hq) eq)).eqTrans ?_
  exact coeff_scalar_character _ _ _ _ _ _ _ hq hF hR (teichmuller_character p k a hp h3 hk ha)

#print axioms prime_lift_period
#print axioms prime_lift_character

end LeanProofs.IPRA.Algebra.FiniteSeries
