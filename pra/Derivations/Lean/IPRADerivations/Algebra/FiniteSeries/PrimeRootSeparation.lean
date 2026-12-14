import IPRADerivations.Algebra.FiniteSeries.GapSeparation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # One inverse certifies separation at prime period

For 0 < i < m choose j with ij = 1 modulo the prime m.
Then (Zⁱ)ʲ = Z. Apply the geometric sum for descending
separation from a power, including at prime-power precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_root_power (q F R S Z m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] prime m) (hi : Γ ⊢[PRAAx] lt i m) (ne : Γ ⊢[PRAAx] neg (i ≐ zero))
    (fixed : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) Z ≐ Z)
    (period : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    let j := primePowerInverse m one i
    Γ ⊢[PRAAx] coeffPower q F R S (coeffPower q F R S Z i) j ≐ Z := by
  intro j
  have nz : Γ ⊢[PRAAx] neg (rem i m ≐ zero) := by
    ipra_rw [Euler.rem_small hm.andE₁ hi] using [neg]
    exact ne
  have inv : Γ ⊢[PRAAx] rem (i*j) m ≐ one :=
    (congrAp2 remF (mul_comm i j) (pw_one m).eqSymm).eqTrans
      (prime_power_inverse m one i hm (le_refl _) nz)
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (root_power_rem _ _ _ _ _ _ _ period).eqTrans ?_
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) inv).eqTrans ?_
  exact (coeff_power_succ _ _ _ _ _ zero).eqTrans
    ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans fixed)

theorem prime_root_separation [ModularCoefficients] (p k F R S Z m D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] prime m)
    (fixed : Γ ⊢[PRAAx] coeffMul (pw p k) F R S (coeffUnit (pw p k) F R S) Z ≐ Z)
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z m ≐ coeffUnit (pw p k) F R S)
    (inv : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S
        (coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) Z)) D ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] separatedPowers (pw p k) F R S Z m := by
  let q := pw p k
  let U := coeffUnit q F R S
  have hq := le_trans hp (le_base_pw hk)
  have sep : Γ ⊢[PRAAx] separationError p k F R S Z := by
    refine separation_error_intro p k F R S Z (coeffMul q F R S U D) (coeffZero q F) ?_
    refine (separator_of_gap _ _ _ _ _ _ hq hF hR fixed inv).eqTrans (sum_congr _ _ ?_ (.eqRefl _))
    refine Prf.eqTrans ?_ (sum_congr _ _ (.eqRefl _) (scalar_zero_vec _ _ _).eqSymm)
    refine Prf.eqTrans ?_ (add_comm_vec _ _ _ _)
    have unit := unit_square q F R S hq hF hR
    exact unit.eqSymm.eqTrans ((zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans
      (sum_congr _ _ (.eqRefl _) unit))
  refine separated_powers_of_errors _ _ _ _ _ _ _ hp hk hF hR period ?_
  ipra_enter [hi,ne] with [hp,hk,hF,hR,hm,fixed,period,sep] using
    [pw,subst_prime,subst_coeffMul,subst_coeffPower,subst_coeffUnit,subst_separationError]
  ipra_scope i sh Δ shifting [m]
  have eq := prime_root_power _ _ _ _ _ _ _ (le_trans hp (le_base_pw hk)) hF hR hm hi ne fixed period
  refine separation_error_of_power _ _ _ _ _ _ (primePowerInverse m' one i) hp hk hF hR ?_
  ipra_rw [eq] using [subst_separationError]
  exact sep

#print axioms prime_root_power
#print axioms prime_root_separation

end LeanProofs.IPRA.Algebra.FiniteSeries
