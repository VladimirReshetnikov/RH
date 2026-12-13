import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedClear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedPower

/-! A coefficient at degree k in X^(p^e) is divisible by p^c when
v_p(k)+c ≤ e, for k positive. Thus every degree not divisible by p^e
contributes a multiple of p, with no direction or pairing hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize subst_integral)
open RationalArithmetic (multiply subst_multiply)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix power subst_power)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open RationalPrimeValuation (nonzero value_multiply value_of_representation subst_nonzero subst_value)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (val)
open ValuationMul (val_one val_congr)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
local notation "ν" => RationalPrimeValuation.value
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_clears (p e A N k c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (hk : Γ ⊢[PRAAx] le k N) (pos : Γ ⊢[PRAAx] le one k)
    (low : Γ ⊢[PRAAx] le (val p k + c) e) :
    Γ ⊢[PRAAx] clears p c (entry (power A N (pw p e)) k) := by
  let q := pw p e
  have hq := Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp.andE₁) e)
  have hl := le_trans hk (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right N hq))
  have id := power_euler A N q k hk hl
  have ok := marked_integral p A N q k hp ha hk
  refine (clears_iff _ _ _ hp).iffMpr ?_
  ipra_enter [nz] with [hp,hq,pos,id,ok,low]
  have b := euler_valuation p k q _ _ hp pos hq nz ok id
  ipra_rw [RationalPrimeValuation.val_prime_power p e hp] at b
  ipra_le sl b + sl low

theorem mixed_power_clears (p e A N k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (hk : Γ ⊢[PRAAx] le k N) (mixed : Γ ⊢[PRAAx] neg (dvd (pw p e) k)) :
    Γ ⊢[PRAAx] clears p one (entry (power A N (pw p e)) k) := by
  have pos : Γ ⊢[PRAAx] le one k := by
    ipra_cases (zero_or_succ k) as [z,s] with [mixed]
    · ipra_rw [z] at mixed
      exact .botE _ (mixed.impE (rem_zero _))
    exact Order.zero_lt_of_eq_succ s
  apply power_clears _ _ _ _ _ _ hp ha hk pos
  ipra_cases (lt_or_le (val p k) e) as [t,h] with [hp,mixed]
  · exact le_congr (succ_eq_add_one _) (.eqRefl _) t
  exact .botE _ (mixed.impE (ValuationAdd.dvd_of_le_val hp.andE₁ h))

#print axioms power_clears
#print axioms mixed_power_clears

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
