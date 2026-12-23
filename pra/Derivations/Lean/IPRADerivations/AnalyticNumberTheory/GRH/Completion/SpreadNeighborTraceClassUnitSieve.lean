import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ConvolutionPrefix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimePowerValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRamanujanCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanTrace

/-! Factor the arithmetic unit trace by the same ascending sieve
used in the metric. The convolution runs at the original cutoff q
even at intermediate conductors. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionSigned (convolution)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val prime_of_isP)
open TerminalVacuumRamanujanCycle (amount subst_amount)
open Primes (prime)
open SourceCoefficientReductionSignedScalar (signed subst_signed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p q k y d e : PTm n}

open FactorVector (R R_pos R_succ subst_R)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_zero)

theorem total_prime (e k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt p (succ q)) :
    Γ ⊢[PRAAx] total (pw p (succ e)) q k ≐ ramanujanFactor p e k zero := by
  refine (convolution_prime e k hp h).eqTrans ?_
  unfold ramanujanFactor amount
  dsimp only
  ipra_rw [rem_zero,rem_zero] using [subst_signed]

theorem unit_advance (hq : Γ ⊢[PRAAx] le one q)
    (ih : Γ ⊢[PRAAx] total (R p q) q k ≐ traceAt p q k) :
    Γ ⊢[PRAAx] total (R (succ p) q) q k ≐ traceAt (succ p) q k := by
  ipra_rcases eq_or_ne (inst2 eB p q) zero as h | h with [hq,ih]
  · have t := (R_succ p q).eqTrans ((congrMul (.eqRefl _) (skip_power hq h)).eqTrans
      (Common.mul_one_right _))
    ipra_rw [t,trace_skip k h] using [subst_total]
    exact ih
  have hp := prime_of_isP (divisor_data h).andE₁
  have u := total_product q k (R_pos p q) (Common.pos_pw (Common.pos_of_two_le hp.andE₁)
    (succ (pred (val p q)))) (coprime_prefix q _ hp)
  ipra_rw [append_power hq h] using [subst_total]
  exact u.eqTrans ((qmul_congr ih (total_prime _ k hp (active_bound hq h))).eqTrans (trace_take k hq h).eqSymm)

theorem unit_prefix (p k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] total (R p q) q k ≐ traceAt p q k := by
  ipra_binduct p using [subst_total,subst_R,subst_traceAt]
  · have r : Γ ⊢[PRAAx] R zero q ≐ one := prod_zero _ _
    unfold traceAt
    ipra_rw [r,rank_zero] using [subst_ramanujan,subst_total]
    exact (total_one _ hq).eqTrans (ramanujan_zero _ _ _ _ _).eqSymm
  · ipra_step [ih] with [hq] using [subst_total,subst_R,subst_traceAt]
    exact unit_advance hq ih

theorem unit_parts (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] traceProduct q k zero ≐
      signed (TerminalVacuumRamanujanTrace.part true q k) (TerminalVacuumRamanujanTrace.part false q k) := by
  have r := FactorVector.reconstruct (Common.pos_of_one_le hq) (Order.lt_succ_of_le (le_refl q))
  have h := unit_prefix (succ q) k hq
  ipra_rw [r] at h using [subst_total]
  exact h.eqSymm.eqTrans (total_parts q k)

#print axioms unit_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
