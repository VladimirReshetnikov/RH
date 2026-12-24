import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiPowerWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProductLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiLevel

/-! # A Jacobi value times its companion is q at every positive precision

All quantities are natural sums. Only three nontriviality tests on
the exponents are needed. When the exponent is hA with q−1 = hM
and A a unit modulo M, these tests reduce to excluding steps whose
endpoints are multiples of M. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialMoments (moment subst_moment)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k j e h M A : PTm n}

def value (q k j e : PTm n) :=
  moment q (j * liftExponent q k e) (liftExponent q k e) (pred q)
ipra_subst value [subst_moment,subst_liftExponent]

theorem product_congruence (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le one k)
    (he : Γ ⊢[PRAAx] le one e) (hj : Γ ⊢[PRAAx] le one j)
    (left : Γ ⊢[PRAAx] neg (dvd (pred q) (j*e)))
    (right : Γ ⊢[PRAAx] neg (dvd (pred q) e))
    (both : Γ ⊢[PRAAx] neg (dvd (pred q) (succ j*e))) :
    Γ ⊢[PRAAx] rem (value q k j e * companionTotal q j (liftExponent q k e)) (pw q k) ≐
      rem q (pw q k) := by
  have vanish := dvd_add_all (power_total_zero hq hk both) (power_total_zero hq hk left)
  have tail := dvd_congr (mul_comm _ _) (dvd_mul_all (monus q two) (lifted_sum_zero hq hk right))
  have eq := power_identity _ hq hj (lift_positive k hq.andE₁ he)
  refine (lifted_product j e hq.andE₁ hk).eqSymm.eqTrans ?_
  refine (rem_add_of_dvd _ vanish).eqSymm.eqTrans ?_
  exact (rem_of_eq ((add_comm _ _).eqTrans eq)).eqTrans (rem_add_of_dvd q tail)

theorem product_at_level (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le one k)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (ua : Γ ⊢[PRAAx] gcd A M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (next : Γ ⊢[PRAAx] neg (dvd M (succ j))) :
    Γ ⊢[PRAAx] rem (value q k j (h*A) * companionTotal q j (liftExponent q k (h*A))) (pw q k) ≐
      rem q (pw q k) := by
  have he := Common.one_le_mul _ _ hh (Common.one_le_of_pos (Euler.pos_of_cop hm ua))
  refine product_congruence hq hk he (OrderTactics.one_le_of_ne_zero ?_)
    (exponent_off hh level ua hj) (exponent_unit hh level hm ua) (exponent_off hh level ua next)
  exact .impI (hj.wk.impE (dvd_congr Prf.hyp0.eqSymm (rem_zero _)))

#print axioms subst_value
#print axioms product_congruence
#print axioms product_at_level

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
