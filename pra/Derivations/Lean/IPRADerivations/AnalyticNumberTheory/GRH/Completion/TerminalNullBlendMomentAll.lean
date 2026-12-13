import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentIntegral

/-! Every multivariate moment is integral at the prime, with no bound on the exponent radix or word. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open SpreadCodedPAdicIntegrality (qIntegral)
open MinorMoment (moment siteIntegrals wordIntegrals integral_of_local)
open MinorLift (fixedData bound horizon transform)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_index (F w s W U : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F U) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (quo (digit F w s) W) U := by
  have e := Division.mul_quo_le (x := digit F w s) (Common.pos_of_one_le hW)
  exact le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hW))
    (le_trans e (le_trans (le_of_lt (tuple_digit_bound F w s hF)) hU))

theorem integral_sites (p J c F Q U b e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F U) :
    Γ ⊢[PRAAx] siteIntegrals p J c F Q U b e w := by
  unfold siteIntegrals
  ipra_enter [_hs] with [hp,hF,hU] using [subst_prime]
  exact local_integral _ _ _ _ _ hp (coefficient_index _ _ _ _ _ hF hU
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _))

theorem all_moments_integral (p F S H Q A l J c U b e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F U) :
    Γ ⊢[PRAAx] qIntegral p (moment (fixedData p F S H Q A l J c U) F Q (succ U) b e) := by
  refine integral_of_local _ _ _ _ _ _ _ _ _ _ _ _ hp ?_
  unfold wordIntegrals
  ipra_enter [_hw] with [hp,hF,hU] using [subst_prime]
  exact integral_sites _ _ _ _ _ _ _ _ _ hp hF hU

#print axioms coefficient_index
#print axioms integral_sites
#print axioms all_moments_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
