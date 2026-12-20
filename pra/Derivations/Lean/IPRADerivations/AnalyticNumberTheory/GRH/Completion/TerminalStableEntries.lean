import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeMatrixTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceWorst

/-! Translate invariance on a prescribed rational basis into ordinary prime-power divisibilities on its unscaled coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (ratio)
open TerminalIndexedValuation (scaled)
open TerminalIndexedCharge (weight)
open TerminalPrimeRecurrence (divides pays_iff)
open TerminalWeightedLocal (weighted subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalPrimeMatrixTests
  (price line paid subst_price subst_line subst_paid prices prices_iff)

theorem price_iff (p a b x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (price p a b x) (weighted p (ratio p a b) x) := by
  have c := scaled p x a b one hp
  have d := pays_iff p x a b one hp
  have e : Γ ⊢[PRAAx] Fm.iff (divides p x a b one) (weighted p (weight p a b one) x) :=
    .andI (.impI (c.wk.iffMp (d.wk.iffMpr .hyp0))) (.impI (d.wk.iffMp (c.wk.iffMpr .hyp0)))
  unfold divides TerminalPrimeRecurrence.demand weight at e
  ipra_rw [one_mul a,one_mul b] at e using [dvd,subst_weighted,RationalPrimeValuation.subst_ratio]
  exact e

#print axioms price_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
