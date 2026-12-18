import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeClockBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeUniformInputs
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeUnitResidual

/-! # The weighted comparison without an auxiliary lift multiplier

Use the unit at every lift. The remaining comparison uses only the
volume ratio, the two level primes and the sizes of the chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs

open_ipra
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (residualColumn residualBudget balanced_of_unit index_column)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (t B D : PTm 1)
  (z : Chart) (V : PTm 2) (n v q p O J M L e N : PTm 1)

def residualClock :=
  let A := residualColumn V q p n v e N
  atClock s t B D z v q p O J M L fun S => residualBudget S A

theorem unit_clock (j : PTm 1) :
    let x := cutoffCoordinate
    let o := data s x t B (level s x t D)
    let K := denominator s x t B
    let d := AggregateInputs.uniform V scalarOne zero q p n j v o.lifts e N
    (Γ ⊢[PRAAx] residualClock s t B D z V n v q p O J M L e N) →
    (Γ ⊢[PRAAx] (d.prices N K).clockBudget s t B D z v q p O J M L) := by
  intro x o K d h
  dsimp only [residualClock,atClock] at h
  exact balanced_of_unit V zero q p n v o.lifts e N K (index_column M L) h

#print axioms unit_clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.PriceInputs
