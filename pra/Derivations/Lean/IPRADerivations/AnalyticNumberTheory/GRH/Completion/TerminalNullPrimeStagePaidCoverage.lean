import IPRADerivations.Algebra.FiniteSeries.GeometricQuotientRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOrderCoverage

/-! # Early coverage at the multiplier of the original loss

The special residues pay for all lifts. At the other inert primes
the order test suffices for rate one. A vanishing collision sum,
as on the ramified branch, works at every rate. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum (skipped_mono)
open TerminalOriginalPrimeLoss (liftMultiplier)
open private boost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem covered_at_rate {L v V : PTm n}
    (rate : Γ ⊢[PRAAx] le v V) (early : Γ ⊢[PRAAx] a.earlyCovered L v) :
    Γ ⊢[PRAAx] a.earlyCovered L V :=
  skipped_mono rate early

theorem paid_coverage (L : PTm n) (ok : Γ ⊢[PRAAx] a.valid) (hL : Γ ⊢[PRAAx] le one L)
    (test : Γ ⊢[PRAAx] (liftMultiplier L a.p ≐ L) ⋎ a.earlyCovered L one) :
    Γ ⊢[PRAAx] a.earlyCovered L (liftMultiplier L a.p) := by
  ipra_cases test as [full,early] with [ok,hL]
  · exact a.covered_of_le ok (le_congr (.eqRefl _) full.eqSymm (le_refl L))
  exact a.covered_at_rate (boost L a.p hL) early

theorem inert_paid_coverage (L : PTm n) (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (hL : Γ ⊢[PRAAx] le one L)
    (test : Γ ⊢[PRAAx] (liftMultiplier L a.p ≐ L) ⋎ OppositeOrder.test a.p a.q L) :
    Γ ⊢[PRAAx] a.earlyCovered L (liftMultiplier L a.p) := by
  apply a.paid_coverage L ok hL
  ipra_cases test as [full,gate] with [ok,hq,hd]
  · exact .orI₁ full
  exact .orI₂ (a.covered_of_order L ok hq hd inert gate)

#print axioms covered_at_rate
#print axioms paid_coverage
#print axioms inert_paid_coverage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
