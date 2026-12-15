import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter
import IPRADerivations.Combinatorics.BellTouchard

/-! # Prime divisors of a factorial times a bounded multiplier

The prime divisors of q M! for 1 ≤ q ≤ M are exactly the primes
up to M. A divisor of any power of M! has no larger prime factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le' dvd_mul' dvd_trans')
open EulerProduct (eB inst2_e)
open Valuation (isP isP_01 prime_of_isP)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divides_factorial (M i : PTm n) (h : Γ ⊢[PRAAx] le i M) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] dvd i (fact M) := by
  have pos := Common.pos_of_one_le hi
  exact dvd_congr_left pos.eqSymm (Primes.dvd_fact (le_congr pos (.eqRefl _) h))

/-- Within the factorial prefix the prime divisor mask is exactly
primality, including indices zero and one. -/
theorem prefix_mask (q M i : PTm n) (hi : Γ ⊢[PRAAx] le i M) :
    Γ ⊢[PRAAx] inst2 eB i (q*fact M) ≐ isP i := by
  rw [inst2_e]
  ipra_rcases (isP_01 i) as absent | present with [hi]
  · exact (mul_eq_zero_of_left absent).eqTrans absent.eqSymm
  · have prime := prime_of_isP present
    have iPos := Common.pos_of_two_le prime.andE₁
    have divF := divides_factorial M i hi (Common.one_le_of_pos iPos)
    have dvd := dvd_congr (mul_comm (fact M) q) (dvd_mul' iPos q divF)
    exact (congrMul present (eqb_of_eq dvd)).eqTrans ((one_mul one).eqTrans present.eqSymm)

/-- When the base level is within the cutoff, every larger
index has inactive correction mask. -/
theorem tail_mask (q M i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hqm : Γ ⊢[PRAAx] le q M) (hi : Γ ⊢[PRAAx] lt M i) :
    Γ ⊢[PRAAx] inst2 eB i (q*fact M) ≐ zero := by
  rw [inst2_e]
  ipra_rcases (isP_01 i) as absent | present with [hq, hqm, hi]
  · exact mul_eq_zero_of_left absent
  · have prime := prime_of_isP present
    have outside := ModularArithmetic.not_dvd_of_lt hq (lt_of_le_of_lt hqm hi)
    have outsideBoth := ModularArithmetic.prime_not_dvd_mul prime outside
      (Combinatorics.BellTouchard.not_dvd_fact prime M hi)
    exact mul_eq_zero_of_right (eqb_of_ne outsideBoth)

theorem cutoff_le (q M : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le M (q*fact M) := by
  have fpos := Primes.fact_pos (Γ := Γ) M
  have hf := dvd_le' (Common.pos_of_one_le hM) (divides_factorial M M (le_refl _) hM) fpos
  exact le_trans hf (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (fact M) hq))

theorem not_dvd_of_factorial_power (p N E d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (late : Γ ⊢[PRAAx] lt N p)
    (pos : Γ ⊢[PRAAx] d ≐ succ (pred d)) (den : Γ ⊢[PRAAx] dvd d (pw (fact N) E)) :
    Γ ⊢[PRAAx] neg (dvd p d) := by
  have unit := ModularArithmetic.prime_not_dvd_power p (fact N) E hp
    (Combinatorics.BellTouchard.not_dvd_fact hp N late)
  exact .impI (unit.wk.impE (dvd_trans' (prime_eq_succ_pred hp.wk) pos.wk Prf.hyp0 den.wk))

#print axioms divides_factorial
#print axioms prefix_mask
#print axioms tail_mask
#print axioms cutoff_le
#print axioms not_dvd_of_factorial_power

end LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport
