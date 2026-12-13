import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentRead

/-! The only bound on the recovered coefficient concerns its index. The sampled power can be arbitrarily high. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open GaussianRationalIntegralRows (integral integral_row_at)
open SpreadCodedPAdicIntegrality (qIntegral qIntegral_congr qIntegral_recode sDivisible_zero_exp)
open Primes (prime)
open ValuationMul (not_dvd_one p_pos)
open MinorMoment (localSum)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gaussian_integer_at_prime (p z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] integral z) : Γ ⊢[PRAAx] qIntegral p z := by
  have no : Γ ⊢[PRAAx] neg (dvd p (denominatorOf (fstT z) * denominatorOf (sndT z))) :=
    .impI ((not_dvd_one hp.andE₁).wk.impE (dvd_congr hz.wk Prf.hyp0))
  have pos := p_pos hp.andE₁
  exact .andI
    (sDivisible_zero_exp (.impI (no.wk.impE (dvd_mul' pos.wk _ Prf.hyp0))))
    (sDivisible_zero_exp (.impI (no.wk.impE (dvd_congr (mul_comm _ _) (dvd_mul' pos.wk _ Prf.hyp0)))))

theorem local_integral (p W l U j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] le (quo l W) U) :
    Γ ⊢[PRAAx] qIntegral p (localSum W l U j) := by
  have hi := lt_congr (.eqRefl _) (reduced_length (Γ := Γ) U j).eqSymm
    (Order.lt_succ_of_le (Common.monus_le_self U (quo l W)))
  exact qIntegral_congr p (local_remainder W l U j hl).eqSymm
    (q_integral_mul hp (visible_integral _ _ hp)
      (qIntegral_recode hp (gaussian_integer_at_prime p _ hp
        (integral_row_at _ _ (reduced_integral U j) hi))))

#print axioms gaussian_integer_at_prime
#print axioms local_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
