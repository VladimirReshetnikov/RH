import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerSteps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodDegree

/-! One-step arithmetic for the compressed block list. Outside the
list both the degree and the ordinary prime power product stay put.
At a retained prime compare the new degree after multiplying by p. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP prime_of_isP val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}


theorem degree_ratio (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] lt p (succ q)) :
    Γ ⊢[PRAAx] degree primeList powerList (rank eB (succ p) q) q * pw p (inst2 eB p q) ≐
      degree primeList powerList (rank eB p q) q * pw p (isP p*val p q) * pw (monus p one) (inst2 eB p q) := by
  ipra_rcases eq_or_ne (inst2 eB p q) zero as h | h with [hq,hp]
  · ipra_rw [skip_prime h,skip_power hq h,h,pw_zero,pw_zero] using [subst_degree]
    ipra_ring
  · have h1 := Common.pos_of_two_le (prime_of_isP (divisor_data h).andE₁).andE₁
    have e := (congrMonus h1 (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
    ipra_rw [take_prime h,degree_step,divisor_one h,Common.pw_one,Common.pw_one,e,take_power hq h] using [subst_degree]
    rw [power_read]
    ipra_rw [prime_at_rank hp h] using [subst_val]
    ipra_ring

#print axioms degree_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
