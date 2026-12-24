import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! # A power vanishing modulo a square and acting as one at small coprime moduli

For C ≥ 2 the exponent C! is at least two. For every positive s ≤ C it
is a multiple of φ(s), so the same power works at all coprime moduli. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorialPowerSelector

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open Totient (phi phi_le_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r C s p : PTm n}

def selector (r C : PTm n) := pw r (fact C)

ipra_subst selector [pw,fact,subst_ap2]

theorem square_dvd (r : PTm n) (hC : Γ ⊢[PRAAx] le two C) :
    Γ ⊢[PRAAx] dvd (r*r) (selector r C) :=
  dvd_congr_left (Common.pw_two r)
    (Common.pw_dvd_of_le r (dvd_le (Primes.dvd_fact hC) (Primes.fact_pos C)))

/-- The remainder form includes modulus one. -/
theorem coprime_mod (hs : Γ ⊢[PRAAx] le one s) (small : Γ ⊢[PRAAx] le s C)
    (unit : Γ ⊢[PRAAx] gcd r s ≐ one) :
    Γ ⊢[PRAAx] rem (selector r C) s ≐ rem one s := by
  let k := quo (fact C) (phi s)
  have div := Primes.factorial_quotient (phi s) C (Order.phi_positive hs)
    (le_trans (phi_le_self s) small)
  have e : Γ ⊢[PRAAx] pw (pw r (phi s)) k ≐ selector r C :=
    (pw_pow r (phi s) k).eqTrans (congrAp2 powF div (.eqRefl r))
  have pos := Common.pos_of_one_le hs
  exact (rem_of_eq e.eqSymm).eqTrans
    ((Order.pw_rem_congr pos (Euler.euler_at unit pos) k).eqTrans (rem_of_eq (Order.pw_one_base k)))

theorem prime_mod (hp : Γ ⊢[PRAAx] Primes.prime p) (small : Γ ⊢[PRAAx] le p C)
    (unit : Γ ⊢[PRAAx] neg (dvd p r)) :
    Γ ⊢[PRAAx] rem (selector r C) p ≐ one :=
  (coprime_mod (le_trans Common.one_le_two hp.andE₁) small
      (Gcd.coprime_symm (gcd_prime hp unit))).eqTrans (Euler.rem_small hp.andE₁ hp.andE₁)

#print axioms square_dvd
#print axioms coprime_mod
#print axioms prime_mod

end LeanProofs.IPRA.AnalyticNumberTheory.FactorialPowerSelector
