import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageCurveLast
import IPRADerivations.Foundations.PowerCutoff

/-! # Choosing the last digit of a priced stage

The choice may use the filling and its histogram. The bound on the
next prime power only needs to hold once the source and the rank
estimates are known, before either branch is selected. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open LeanProofs.IPRA.Foundations.PowerCutoff (cutoff covers)
open TerminalNullChoice.Stage (baseShift)
open TerminalNullFrame.LiftSubst.Theta (curveLast)
open TerminalNullFrame.SiteRead (tableBounds exactCounts)
open TerminalOriginalPrimeExponent (SourceData)
open Totient (phi)

structure StageCutoff (Γ : List (Fm PTm 1)) (z : SourceData) (p h j g : PTm 1) where
  last : PTm 1
  bound : ∀ {c : PTm 1}, (Γ ⊢[PRAAx] ready z c) → (Γ ⊢[PRAAx] Primes.prime p) →
    (Γ ⊢[PRAAx] lt one z.rank) → (Γ ⊢[PRAAx] le one h) →
    (Γ ⊢[PRAAx] le (baseShift z.rank h) (succ two*g)) →
    (Γ ⊢[PRAAx] le z.far (pw p (succ last)))

namespace StageCutoff

variable {Γ : List (Fm PTm 1)}

def standard (z : SourceData) (p h j g : PTm 1) : StageCutoff Γ z p h j g where
  last := cutoff z.far p
  bound := by
    intro _ _ hp _ _ _
    have far := covers z.far p one hp.andE₁ (le_refl one)
    ipra_rw [one_mul] at far
    exact far

def ofTrace (z : SourceData) (p h j g r V G Z : PTm 1) :
    let a := z.primeStage p .inert h j g zero zero
    (Γ ⊢[PRAAx] tableBounds V r (phi z.conductor) a.rank) →
    (Γ ⊢[PRAAx] exactCounts V a.counts (phi z.conductor) a.rank) →
    StageCutoff Γ z p h j g := by
  intro a columns hist
  refine ⟨curveLast p (a.traceDegree r V a.rank G Z), ?_⟩
  intro c rd hp hm hh room
  exact z.trace_last_far p h j g r V G Z rd hp hm hh room columns hist

#print axioms standard
#print axioms ofTrace

end StageCutoff
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
