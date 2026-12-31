import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.BinderTactics

/-! # A product of distinct primes has no nontrivial square divisor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Primes

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coprime_factor {p q d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) (h : Γ ⊢[PRAAx] dvd (d*d) (p*q)) :
    Γ ⊢[PRAAx] gcd p d ≐ one := by
  apply gcd_prime hp
  ipra_enter [hd] with [hp,hq,ne,h]
  have e := factor_of_dvd (dvd_trans_all (dvd_mul_pair hd hd) h)
  have t := mul_eq_cancel_at (prime_eq_succ_pred hp) (e.eqTrans (mul_assoc _ _ _))
  exact ne.impE (prime_eq_of_dvd hq hp.andE₁ (dvd_of_multiple t))

theorem square_divisor_one {p q d : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (ne : Γ ⊢[PRAAx] neg (p ≐ q)) (h : Γ ⊢[PRAAx] dvd (d*d) (p*q)) :
    Γ ⊢[PRAAx] d ≐ one := by
  have hd := dvd_trans_all (dvd_mul_all d (dvd_refl d)) h
  have cp := coprime_factor hp hq ne h
  have cq := coprime_factor hq hp (Order.ne_symm ne) (dvd_congr (mul_comm p q) h)
  exact (Gcd.gcd_of_dvd hd).eqSymm.eqTrans ((Gcd.gcd_mul_of_coprime q cp).eqTrans cq)

#print axioms square_divisor_one

end LeanProofs.IPRA.AnalyticNumberTheory.Primes
