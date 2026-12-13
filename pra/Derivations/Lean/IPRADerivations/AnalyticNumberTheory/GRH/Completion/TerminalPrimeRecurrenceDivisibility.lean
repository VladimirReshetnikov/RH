import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceSlope
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-! Express a rational Newton coefficient price as one ordinary prime-power divisibility. A zero numerator passes without a valuation convention for zero. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalPrimeValuation (nonzero value)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (val)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)
open TerminalIndexedValuation (pays)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def demand (p c a b k : PTm n) :=
  monus (val p (denominatorOf c)+k*b) (k*a)

def divides (p c a b k : PTm n) :=
  dvd (pw p (demand p c a b k)) (zabs (numeratorOf c))

theorem comparison (p c a b k : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (zle (ZT.ofNat zero) (value p c+ZT.ofNat k*(⟨a,b⟩ : ZT n)))
      (le (demand p c a b k) (val p (zabs (numeratorOf c)))) := by
  let d := val p (denominatorOf c)
  let u := val p (zabs (numeratorOf c))
  change Γ ⊢[PRAAx] Fm.iff (le (zero+(d+(k*b+zero*a))) ((u+(k*a+zero*b))+zero))
    (le (monus (d+k*b) (k*a)) u)
  refine .andI ?_ ?_
  · ipra_enter [h]
    exact Order.monus_le_of_le_add (by ipra_le! with [h])
  · ipra_enter [h]
    exact le_congr (by ipra_ring) (by ipra_ring)
      (le_trans (Common.le_add_monus (d+k*b) (k*a)) (add_le_add_left _ h))

theorem pays_iff (p c a b k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (pays p c a b k) (divides p c a b k) := by
  let U := zabs (numeratorOf c)
  refine .andI ?_ ?_
  · ipra_enter [paid] with [hp]
    ipra_cases (zero_or_succ U) as [hz,hu] with [hp,paid]
    · exact dvd_congr hz.eqSymm (rem_zero _)
    · exact dvd_of_le_val hp.andE₁ ((comparison p c a b k).iffMp
        (paid.impE (Common.one_le_of_pos hu)))
  · unfold pays
    ipra_enter [div,h] with [hp]
    exact (comparison p c a b k).iffMpr
      (le_val_of_dvd hp.andE₁ (Common.pos_of_one_le h) div)

#print axioms comparison
#print axioms pays_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeRecurrence
