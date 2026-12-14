import IPRADerivations.Algebra.PowerDifference
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA

/-! # A finite Teichmüller lift

The power `g^(p^(k−1))` retains the residue of g at p. For a unit
it has order dividing p−1 at precision p^k, hence also dividing
p^e−1 at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd geom_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_geometric_period (p e : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] pw p e ≐ succ (gd p one e * pred p) := by
  ipra_lc natEq (geom_sum (Γ := Γ) p e) +
    Groth.ι (Q.mk _ (gd p one e)) * natEq (Euler.N_pos hp)

def teichmullerPower (p k g : PTm n) := pw g (pw p (pred k))
ipra_subst teichmullerPower [pw]

theorem teichmuller_residue (p k g : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (teichmullerPower p k g) p ≐ rem g p := by
  unfold teichmullerPower
  ipra_rw [power_geometric_period p (pred k) hp.andE₁] using [rem,pw]
  exact RSA.fermat_pow hp g _

theorem teichmuller_unit (p k g : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (pw (teichmullerPower p k g) (pred p)) (pw p k) ≐ rem one (pw p k) := by
  have cop := Euler.cop_comm' hp.andE₁ (gcd_prime hp hg)
  have high := Totient.coprime_pow (Euler.pos_of_cop hp.andE₁ cop) cop k
  have index := congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)
  have last : Γ ⊢[PRAAx] monus p one ≐ pred p :=
    (monus_succ _ _).eqTrans (congrPred (monus_zero _))
  have period : Γ ⊢[PRAAx] Totient.phi (pw p k) ≐ pw p (pred k) * pred p :=
    (congrAp2 (sumF Totient.totBody) index index).eqTrans
      ((PhiLower.phi_ppow hp (pred k)).eqTrans (congrMul (.eqRefl _) last))
  unfold teichmullerPower
  ipra_rw [pw_pow,period.eqSymm] using [rem,pw]
  exact Euler.euler_at high (Euler.N_pos (le_trans hp.andE₁ (le_base_pw hk)))

theorem teichmuller_period (p k e g : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (pw (teichmullerPower p k g) (pred (pw p e))) (pw p k) ≐ one := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have index := (congrPred (power_geometric_period p e hp.andE₁)).eqTrans
    ((pred_succ _).eqTrans (mul_comm _ _))
  have period := Order.pw_rem_congr (Euler.N_pos hq) (teichmuller_unit p k g hp hk hg) (gd p one e)
  ipra_rw [index,← pw_pow,period,Order.pw_one_base] using [rem,pw]
  exact Euler.rem_small hq hq

theorem teichmuller_reduced_period (p k e g : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (pw (rem (teichmullerPower p k g) (pw p k)) (pred (pw p e))) (pw p k) ≐ one := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  exact (Order.pw_rem_congr (Euler.N_pos hq) (Euler.rem_rem hq _) _).eqTrans
    (teichmuller_period p k e g hp hk hg)

#print axioms power_geometric_period
#print axioms subst_teichmullerPower
#print axioms teichmuller_residue
#print axioms teichmuller_unit
#print axioms teichmuller_period
#print axioms teichmuller_reduced_period

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
