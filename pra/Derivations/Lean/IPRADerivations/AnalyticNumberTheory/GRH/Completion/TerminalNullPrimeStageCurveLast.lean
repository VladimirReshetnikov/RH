import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageDegreeFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSource
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource

/-! # Choosing the curve cutoff before the stage validity proof

The unmarked inert placeholder has the same trace degree, counts and rank
as either actual stage, including the short stage with its orbit marks. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData

open_ipra
open TerminalGainCofinalSource (ready)
open TerminalNullChoice.Stage (baseShift)
open TerminalNullFrame (stageDegree stage_degree_far curve_last_far)
open TerminalNullFrame.LiftSubst.Theta (curveLast)
open TerminalNullFrame.SiteRead (tableBounds exactCounts)
open Totient (phi)

variable (z : SourceData) {Γ : List (Fm PTm 1)} {c : PTm 1}

def stageLast (p h j g : PTm 1) :=
  curveLast p (stageDegree z.conductor z.modulus z.places z.near z.far z.base z.rank h j g)

theorem stage_degree_bounds (h j g : PTm 1) (rd : Γ ⊢[PRAAx] ready z c) :
    Γ ⊢[PRAAx] le one z.far ⋏
      le z.far (stageDegree z.conductor z.modulus z.places z.near z.far z.base z.rank h j g) := by
  unfold ready at rd
  ipra_rcases rd as ⟨_,_,_,hD,_,hx,hN,hb,div,_⟩
  exact .andI (le_trans hx hN) (stage_degree_far _ _ _ _ _ _ _ _ _ _ hD hx hb div)

theorem stage_last_far (p h j g : PTm 1)
    (rd : Γ ⊢[PRAAx] ready z c) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] le z.far (pw p (succ (z.stageLast p h j g))) := by
  have bounds := z.stage_degree_bounds h j g rd
  exact curve_last_far hp bounds.andE₁ bounds.andE₂

theorem trace_last_far (p h j g r V G Z : PTm 1)
    (rd : Γ ⊢[PRAAx] ready z c) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hm : Γ ⊢[PRAAx] lt one z.rank) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift z.rank h) (succ two*g)) :
    let a := z.primeStage p .inert h j g zero zero
    let d := a.traceDegree r V a.rank G Z
    (Γ ⊢[PRAAx] tableBounds V r (phi z.conductor) a.rank) →
    (Γ ⊢[PRAAx] exactCounts V a.counts (phi z.conductor) a.rank) →
    (Γ ⊢[PRAAx] le z.far (pw p (succ (curveLast p d)))) := by
  intro a d columns hist
  have bounds := z.stage_degree_bounds h j g rd
  have eqn := a.trace_degree_eq r V G Z hm hh room columns hist
  exact curve_last_far hp bounds.andE₁ (le_congr (.eqRefl _) eqn.eqSymm bounds.andE₂)

#print axioms stage_degree_bounds
#print axioms stage_last_far
#print axioms trace_last_far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData
