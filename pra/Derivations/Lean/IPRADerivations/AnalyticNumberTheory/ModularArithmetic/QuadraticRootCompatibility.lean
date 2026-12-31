import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticRootLift
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Reducing the precision of modular inverses and quadratic roots

The two inverse computations solve the same equation modulo p^k. For
the root iteration x ↦ t + x², each step beyond the kth preserves
the residue modulo t^k. This also gives stability modulo p^k when p ∣ t.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ModularArithmetic

open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)

/-- The extra digit keeps both inverse moduli greater than one, even at k = 0. -/
theorem prime_power_inverse_compatible (p a k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] neg (dvd p a)) (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] rem (primePowerInverse p (succ l) a) (pw p k) ≐
      rem (primePowerInverse p (succ k) a) (pw p k) := by
  have reduce (d : PTm n) (hd : Γ ⊢[PRAAx] le k d) :
      Γ ⊢[PRAAx] rem (a * primePowerInverse p (succ d) a) (pw p k) ≐ rem one (pw p k) := by
    have inv := prime_power_inverse p _ a hp (Common.one_le_succ d) ha
    have div := Common.pw_dvd_of_le p (le_trans hd (le_succ_self d))
    exact (rem_of_eq (mul_comm _ _)).eqTrans
      ((rem_rem_of_dvd div).eqSymm.eqTrans (rem_of_eq inv))
  have cop := coprime_pow_right (Gcd.coprime_symm (gcd_prime hp ha)) k
  exact Gcd.rem_mul_cancel_of_coprime cop ((reduce l hkl).eqTrans (reduce k (le_refl k)).eqSymm)

/-- A sequence stabilizes modulo t^k once each step at i gains t^i. -/
theorem stable_of_consecutive (f : PR 2) (t k l : PTm n)
    (step : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (a i : PTm m),
      Δ ⊢[PRAAx] rem (ap2 f (succ i) a) (pw a i) ≐ rem (ap2 f i a) (pw a i))
    (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] rem (ap2 f l t) (pw t k) ≐ rem (ap2 f k t) (pw t k) := by
  have aux (d : PTm n) :
      Γ ⊢[PRAAx] rem (ap2 f (k+d) t) (pw t k) ≐ rem (ap2 f k t) (pw t k) := by
    ipra_induct d using [subst_ap2,pw,rem]
    · ipra_rw [add_zero k] using [rem,subst_ap2]
    · ipra_step [ih] using [subst_ap2,pw,rem]
      ipra_scope i sh Δ shifting [t,k]
      ipra_rw [add_succ k' i] using [rem,subst_ap2]
      exact (rem_congr_of_dvd (Common.pw_dvd_of_le t' (le_add_right k' i))
        (step t' (k'+i))).eqTrans ih
  ipra_rw [eq_add_of_le hkl] using [rem,subst_ap2]
  exact aux (monus l k)

#print axioms stable_of_consecutive
#print axioms prime_power_inverse_compatible

end ModularArithmetic

namespace QuadraticRootLift

/-- At any fixed iteration count the root respects congruence of its parameter. -/
theorem root_congr (t u M j : PTm n) (hc : Γ ⊢[PRAAx] rem t M ≐ rem u M) :
    Γ ⊢[PRAAx] rem (root t j) M ≐ rem (root u j) M := by
  ipra_induct j using [subst_root,rem]
  · exact rem_of_eq ((root_zero t).eqTrans (root_zero u).eqSymm)
  · ipra_step [ih] with [hc] using [subst_root,rem]
    ipra_rw [root_succ,root_succ] using [subst_root,rem]
    exact Division.rem_add_congr_all hc (Division.rem_mul_congr_all ih ih)

theorem root_compatible (p t u k l : PTm n) (ht : Γ ⊢[PRAAx] dvd p t)
    (hc : Γ ⊢[PRAAx] rem t (pw p k) ≐ rem u (pw p k)) (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] rem (root t l) (pw p k) ≐ rem (root u k) (pw p k) := by
  have stable : Γ ⊢[PRAAx] rem (root t l) (pw t k) ≐ rem (root t k) (pw t k) := by
    refine ModularArithmetic.stable_of_consecutive _ t k l ?_ hkl
    intro m Δ a i
    exact rem_congr_of_dvd (Common.pw_dvd_of_le a (le_succ_self i)) (consecutive a i)
  exact (rem_congr_of_dvd (Common.pw_dvd_of_dvd k ht) stable).eqTrans (root_congr t u _ k hc)

#print axioms root_congr
#print axioms root_compatible

end QuadraticRootLift

end LeanProofs.IPRA.AnalyticNumberTheory
