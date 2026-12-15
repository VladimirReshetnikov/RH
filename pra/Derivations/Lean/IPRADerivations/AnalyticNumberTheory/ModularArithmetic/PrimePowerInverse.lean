import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Core.LogicTactics

/-! # Inversion of a nonzero residue at prime-power precision

Lift coprimality from p to p^k, then choose the bounded Bézout
representative of the inverse modulo p^k. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_inv {k l : ℕ} (σ : Fin k → PTm l) (c q : PTm k) :
    Syn.subst σ (PowerResidue.inv c q) = PowerResidue.inv (Syn.subst σ c) (Syn.subst σ q) := by
  simp only [PowerResidue.inv, PowerResidue.bS, PowerResidue.bT, PowerResidue.bC, Bezout.subst_cur, subst_eqb, gcd,
    subst_ex2, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

def primePowerInverse (p k b : PTm n) := PowerResidue.res b (pw p k) one
@[simp] theorem subst_primePowerInverse {m : ℕ} (σ : Fin n → PTm m) (p k b : PTm n) :
    Syn.subst σ (primePowerInverse p k b) =
      primePowerInverse (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ b) := by
  simp only [primePowerInverse, PowerResidue.res, rem, pw, subst_ap2, PTm.subst_mul, subst_inv,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem prime_power_inverse_lt (p k b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] lt (primePowerInverse p k b) (pw p k) :=
  PowerResidue.res_lt (le_trans hp.andE₁ (le_base_pw hk))

theorem prime_power_inverse (p k b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    Γ ⊢[PRAAx] rem (primePowerInverse p k b * b) (pw p k) ≐ one := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have cop := Euler.cop_comm' hp.andE₁ (gcd_prime hp hb)
  have high := Totient.coprime_pow (Euler.pos_of_cop hp.andE₁ cop) cop k
  exact (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
    ((PowerResidue.res_spec hq high).eqTrans (Euler.rem_small hq hq))

#print axioms subst_inv
#print axioms subst_primePowerInverse
#print axioms prime_power_inverse_lt
#print axioms prime_power_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
