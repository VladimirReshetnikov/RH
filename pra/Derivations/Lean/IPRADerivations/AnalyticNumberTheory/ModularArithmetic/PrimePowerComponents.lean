import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Core.SubstCommand

/-! # Prime-power components of a modulus

The exact p-part of K is coprime to its complement when K is positive.
For distinct primes p and q, the p-part still divides the complement
of the q-part, even when K is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open Valuation (isP val)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left coprime_pow_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primePart (p K : PTm n) := pw p (val p K)

ipra_subst primePart [val,pw,subst_ap2]

theorem part_positive (p K : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (primePart p K) :=
  Common.one_le_of_pos (Valuation.pw_val_pos (m := K) hp.andE₁)

theorem part_dvd (p K : PTm n) : Γ ⊢[PRAAx] dvd (primePart p K) K :=
  Valuation.val_dvd

/-- Passing to a divisor lowers each local precision. -/
theorem part_dvd_of_dvd (p K d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K) :
    Γ ⊢[PRAAx] dvd (primePart p d) (primePart p K) :=
  Common.pw_dvd_of_le p (Valuation.exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le hk)
    (dvd_trans_all (part_dvd p d) hd))

theorem part_coprime (p K : PTm n) (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gcd (primePart p K) (quo K (primePart p K)) ≐ one :=
  Valuation.coprime_prime_power_cofactor hp (Common.pos_of_one_le hk)

theorem complement_positive (p K : PTm n) (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (quo K (primePart p K)) :=
  Common.one_le_of_pos (Valuation.cof_eq_succ_pred hp.andE₁ (Common.pos_of_one_le hk))

theorem part_other (p q K : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hne : Γ ⊢[PRAAx] neg (p ≐ q)) :
    Γ ⊢[PRAAx] dvd (primePart p K) (quo K (primePart q K)) := by
  have cop := Gcd.gcd_distinct_primes hp hq hne
  exact Gcd.gauss (coprime_pow_right (coprime_pow_left cop (val p K)) (val q K))
    (dvd_congr (factor_of_dvd (part_dvd q K)) (part_dvd p K))

#print axioms part_positive
#print axioms part_dvd
#print axioms part_dvd_of_dvd
#print axioms part_coprime
#print axioms complement_positive
#print axioms part_other

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
