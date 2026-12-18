import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLeastCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormPricing

/-! # The minimal correction for the aggregate lift estimate

At a fixed signed comparison column and degree, the correction is
computed from the stack. It need not be supplied with a witness.
The only numerical test combines its logarithm with the signed column
at the actual scheduled mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (leastCorrection leastPrice least_price least_local)
open TerminalEmbeddingSource (fees)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (schedule)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)} (d : AggregateInputs)

def leastClock (s : Inputs) (t B D v : PTm 1) (z : Chart) (M L N g : PTm 1) (R : ZB) :=
  let x := cutoffCoordinate
  let o := data s x t B (level s x t D)
  let K := denominator s x t B
  let A := copies (fees d.rows one o.lifts) g
  d.normClock s t B D v z M L N g R (leastPrice A R z.clearing N K)

theorem weighted_of_least (s : Inputs) (t B D r v : PTm 1) (z : Chart) (g : PTm 1)
    (R : ZB) (hg : Γ ⊢[PRAAx] le one g)
    (hd : Γ ⊢[PRAAx] le one z.degree) (hc : Γ ⊢[PRAAx] le one z.clearing) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let K := denominator s x t B
    let N := z.extent o
    let Z := d.normReserve o.lifts N g R
    let I := d.bareAt N K Z
    let y := reserveChart z (d.models.extra s t B o z v I)
    let c := schedule s x t B p D r y
    (Γ ⊢[PRAAx] le one K) → (Γ ⊢[PRAAx] le two p) →
    (Γ ⊢[PRAAx] d.leastClock s t B D v z c.mesh c.horizon N g R) →
    (Γ ⊢[PRAAx] d.models.weighted s t B D r z v I) := by
  intro x p o K N Z I y c hK hp price
  let A := copies (fees d.rows one o.lifts) g
  let q := leastCorrection A R z.clearing N
  let ζ := leastPrice A R z.clearing N K
  exact d.weighted_of_norm s t B D r v z g q R ζ hg hd hc hK hp
    (least_price A R z.clearing N hK) (least_local A R N hc) price

#print axioms weighted_of_least

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs
