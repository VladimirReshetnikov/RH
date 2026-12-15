import IPRADerivations.Algebra.FiniteSeries.InverseScalarAction
import IPRADerivations.Algebra.FiniteSeries.RescaleScalarDegree
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter

/-! # Undo a scalar power at prime-power precision

When p does not divide b, multiplication by b^j can be undone on
reduced coefficients. The unit condition prevents changing the code
of the original entry when removing the factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse prime_power_inverse prime_not_dvd_power)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem unscale_prime_power (p k F b j A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hb : Γ ⊢[PRAAx] neg (dvd p b))
    (fixed : Γ ⊢[PRAAx] coeffScale (pw p k) F one A ≐ A)
    (eq : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw b j) A ≐ B) :
    Γ ⊢[PRAAx] A ≐ coeffScale (pw p k) F (primePowerInverse p k (pw b j)) B := by
  have hq := le_trans Common.one_le_two (le_trans hp.andE₁ (le_base_pw hk))
  have inv := prime_power_inverse p k (pw b j) hp hk (prime_not_dvd_power _ _ _ hp hb)
  have right := (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans inv
  exact (fixed.eqSymm.eqTrans (coeff_inverse_scale _ _ _ _ _ hq right).eqSymm).eqTrans
    (scalar_right_congr _ _ _ eq)

theorem unscale_prime_power_entry (p k F R S N b j P i B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hb : Γ ⊢[PRAAx] neg (dvd p b))
    (unit : Γ ⊢[PRAAx] jetMul (pw p k) F R S N (jetUnit (pw p k) F R S N) P ≐ P)
    (hi : Γ ⊢[PRAAx] lt i N)
    (eq : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw b j) (entry P i) ≐ B) :
    Γ ⊢[PRAAx] entry P i ≐ coeffScale (pw p k) F (primePowerInverse p k (pw b j)) B := by
  have hq := le_trans Common.one_le_two (le_trans hp.andE₁ (le_base_pw hk))
  have fixed := unit_fixed_entry _ _ _ _ _ _ _ hq unit hi
  refine unscale_prime_power _ _ _ _ _ _ _ hp hk hb ?_ eq
  exact (scalar_right_congr _ _ _ fixed.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ hq).eqTrans fixed)

theorem cancel_prime_power_scale (p k F b j A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hb : Γ ⊢[PRAAx] neg (dvd p b))
    (ha : Γ ⊢[PRAAx] coeffScale (pw p k) F one A ≐ A)
    (hc : Γ ⊢[PRAAx] coeffScale (pw p k) F one B ≐ B)
    (eq : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw b j) A ≐ coeffScale (pw p k) F (pw b j) B) :
    Γ ⊢[PRAAx] A ≐ B :=
  (unscale_prime_power _ _ _ _ _ _ _ hp hk hb ha eq).eqTrans
    (unscale_prime_power _ _ _ _ j _ _ hp hk hb hc (.eqRefl _)).eqSymm

#print axioms unscale_prime_power
#print axioms unscale_prime_power_entry
#print axioms cancel_prime_power_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
