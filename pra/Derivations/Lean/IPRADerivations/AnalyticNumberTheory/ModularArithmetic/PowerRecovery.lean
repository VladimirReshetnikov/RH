import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! # Recover an exponent prime to the residue characteristic

Use a reduced Bézout inverse modulo the period (p^k)^N. Keeping the
quotient in the conclusion makes it possible to use the ordinary
addition and multiplication laws for powers directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_sub')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recoveryExponent (p k N m : PTm n) := PowerResidue.res m (pw (pw p k) N) one

@[simp] theorem subst_recoveryExponent {l : ℕ} (σ : Fin n → PTm l) (p k N m : PTm n) :
    Syn.subst σ (recoveryExponent p k N m) =
      recoveryExponent (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ N) (Syn.subst σ m) := by
  simp only [recoveryExponent, PowerResidue.res, rem, pw, subst_ap2, PowerResidue.inv,
    PowerResidue.bS, PowerResidue.bT, PowerResidue.bC, Bezout.subst_cur, subst_eqb, gcd, subst_ex2,
    PTm.subst_add, PTm.subst_mul, PTm.subst_monus, PTm.subst_pred, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem recovery_exponent (p k N m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hN : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] neg (dvd p m)) :
    let Q := pw (pw p k) N
    let r := recoveryExponent p k N m
    Γ ⊢[PRAAx] m*r ≐ Q * quo (m*r) Q + one := by
  intro Q r
  have hQ : Γ ⊢[PRAAx] le two Q := le_trans hp.andE₁ (le_trans (le_base_pw hk) (le_base_pw hN))
  have cop := Euler.cop_comm' hp.andE₁ (gcd_prime hp hm)
  have pos := Euler.pos_of_cop hp.andE₁ cop
  have high := Totient.coprime_pow pos (Totient.coprime_pow pos cop k) N
  exact (Euler.rem_decomp hQ (m*r)).eqTrans
    (congrAdd (.eqRefl _) ((PowerResidue.res_spec hQ high).eqTrans (Euler.rem_small hQ hQ)))

theorem prime_not_dvd_pred_power (p e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] neg (dvd p (pred (pw p e))) := by
  have pos := Euler.N_pos hp.andE₁
  have split := (Euler.N_pos (le_trans hp.andE₁ (le_base_pw he))).eqTrans
    ((succ_eq_add_one _).eqTrans (add_comm _ _))
  have div := dvd_congr split (base_divides_power p e hp.andE₁ he)
  have small := Euler.rem_small hp.andE₁ hp.andE₁
  exact .impI (succ_ne_zero' _ (small.wk.eqSymm.eqTrans (dvd_sub' pos.wk div.wk Prf.hyp0)))

/-- A period given by m + 1 = p^e is prime to p. -/
theorem prime_not_dvd_of_succ_power (p e m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le one e)
    (size : Γ ⊢[PRAAx] succ m ≐ pw p e) :
    Γ ⊢[PRAAx] neg (dvd p m) := by
  have eq := succ_inj (size.eqTrans (Euler.N_pos (le_trans hp.andE₁ (le_base_pw he))))
  exact .impI ((prime_not_dvd_pred_power p e hp he).wk.impE (dvd_congr eq.wk Prf.hyp0))

#print axioms prime_not_dvd_of_succ_power
#print axioms subst_recoveryExponent
#print axioms recovery_exponent
#print axioms prime_not_dvd_pred_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
