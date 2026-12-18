import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeAggregateInputs
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateUniform

/-! # Uniform lift inputs for the scalar comparison

The pair of valuation bounds on the local chart is equivalent, after
choosing the power and lift rows, to the auxiliary bound alone. The
schedule and the weighted comparison must still use the actual chart
made with that power and those rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs

open_ipra
open PrimeRemainderCofinalPrincipalLevel (farCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open SignedPrimeHeight (liftPower equalRows auxiliaryTest valuation_of_auxiliary aggregate_of_valuation
  valuation_of_aggregate auxiliary_of_valuation)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalCorrectedGram (Data)
open TerminalRateClearing (denominator)

variable {Γ : List (Fm PTm 1)}

def uniform (V M : PTm 2) (u q p f j v m D N : PTm 1) : AggregateInputs :=
  ⟨liftPower m N,M,u,equalRows V M u q p f v m D N,f,j⟩

theorem uniform_tests (s : Inputs) (t B : PTm 1) (o : SourceData) (τ h r : PTm 1)
    (a : Data 1) (G V M : PTm 2) (u q p f j v : PTm 1)
    (hd : Γ ⊢[PRAAx] le one a.degree)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := (localChart o one τ h r a G V).extent o
    let d := uniform V M u q p f j v o.lifts a.degree N
    let z := localChart o d.P τ h r a G V
    (Γ ⊢[PRAAx] auxiliaryTest G q p j a.degree N) →
    (Γ ⊢[PRAAx] d.tests s t B o z v q p d.rows) := by
  intro N d z aux
  exact aggregate_of_valuation (denominator s cutoffCoordinate t B)
    (monus (farCutoff s cutoffCoordinate t) two) hd hq hp
    (valuation_of_auxiliary V M u f v o.lifts aux)

theorem auxiliary_of_tests (d : AggregateInputs) (s : Inputs) (t B : PTm 1) (o : SourceData)
    (τ h r : PTm 1) (a : Data 1) (G V : PTm 2) (q p : PTm 1)
    (hd : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] le one d.P)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let z := localChart o d.P τ h r a G V
    (Γ ⊢[PRAAx] d.tests s t B o z a.columnCount q p d.rows) →
    (Γ ⊢[PRAAx] auxiliaryTest G q p d.h a.degree (z.extent o)) := by
  intro z tests
  exact auxiliary_of_valuation hw
    (valuation_of_aggregate (K := denominator s cutoffCoordinate t B)
      (J := monus (farCutoff s cutoffCoordinate t) two) (V := V) (G := G)
      (R := d.rows) (M := d.M) (u := d.u) (n := d.f) (v := a.columnCount)
      (m := o.lifts) hd hq hp tests)

#print axioms uniform_tests
#print axioms auxiliary_of_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.AggregateInputs
