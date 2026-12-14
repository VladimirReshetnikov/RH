import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPower

/-! # A complementary character for a finite Teichmüller lift

For p ≥ 3 the character of weight −(p+1) on a unit of order
dividing p−1 is obtained by lifting the (p−3)-rd power. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_not_dvd_power (p g r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] neg (dvd p (pw g r)) := by
  have cop := Totient.coprime_pow (Euler.N_pos hp.andE₁) (gcd_prime hp hg) r
  have pos := Euler.pos_of_cop hp.andE₁ (Euler.cop_rem hp.andE₁ (Euler.cop_comm' hp.andE₁ cop))
  exact .impI (succ_ne_zero' _ (pos.wk.eqSymm.eqTrans Prf.hyp0))

theorem teichmuller_power (p k g r : PTm n) :
    Γ ⊢[PRAAx] teichmullerPower p k (pw g r) ≐ pw (teichmullerPower p k g) r := by
  unfold teichmullerPower
  exact (pw_pow _ _ _).eqTrans
    ((congrAp2 powF (mul_comm _ _) (.eqRefl _)).eqTrans (pw_pow _ _ _).eqSymm)

theorem character_exponents (p : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] succ p + pred (pred (pred p)) ≐ pred p * two := by
  have eq : Γ ⊢[PRAAx] p ≐ succ (succ (succ (monus p (succ two)))) :=
    (eq_add_of_le h3).eqTrans (by ipra_ring)
  ipra_rw [eq,pred_succ,pred_succ,pred_succ]
  ipra_ring

theorem teichmuller_character (p k g : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hk : Γ ⊢[PRAAx] le one k) (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    let z := teichmullerPower p k g
    let s := rem (teichmullerPower p k (pw g (pred (pred (pred p))))) (pw p k)
    Γ ⊢[PRAAx] rem (pw z (succ p) * s) (pw p k) ≐ one := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine (Euler.rem_mul_rem hq _ _).eqTrans ?_
  have high := Order.pw_rem_congr (Euler.N_pos hq) (teichmuller_unit p k g hp hk hg) two
  ipra_rw [teichmuller_power,← pw_add,character_exponents p h3,← pw_pow,high,Order.pw_one_base]
    using [rem,pw]
  exact Euler.rem_small hq hq

#print axioms prime_not_dvd_power
#print axioms teichmuller_power
#print axioms character_exponents
#print axioms teichmuller_character

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
