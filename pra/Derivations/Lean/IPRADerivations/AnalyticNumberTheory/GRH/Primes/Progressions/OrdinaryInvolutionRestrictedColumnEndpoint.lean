import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionProjectedFormEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateProjectedColumn

/-! The selected columns share one exponent for the restricted chain
before projection. Compute both parts of the Gram budget from this
rate and use them for the trace readings themselves. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (base)
open TerminalRateClearing (denominator)
open TerminalRateObservations (readings)
open TerminalRateProjectedColumn (projected auxiliary covolume)

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) (C : ZT 1)

/-- Only the two multiplier exponents of the original archimedean
budget are used. The new Gram exponents do not use the final mesh. -/
def fromColumn : ArchProgram := { a with arch := {
  a.arch with covolume := covolume S t a.logScale (a.columns S t) C, short := auxiliary S t a.logScale } }

def columnTests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let b := (a.program S t).budget
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    readings a.traces r a.heights (a.fromColumn S t C).prior d a.extra ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    TerminalRateProjectedColumn.tests S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
      b a.traces.columns C

theorem projected_tests {Γ : List (Fm PTm 1)} (h : Γ ⊢[PRAAx] a.columnTests S t C) :
    Γ ⊢[PRAAx] (a.fromColumn S t C).projectedFormTests S t := by
  dsimp only [columnTests] at h
  ipra_rcases h as ⟨hB,levels,read,hp,full,localRows,money⟩
  let p := a.schedule S t
  have pay := projected S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
    (a.program S t).budget a.traces.columns C money
  exact ipra_and [hB, levels, read, hp, full, localRows, pay]

end ArchProgram

structure RestrictedColumnWitness (y : PTm 1) where
  program : ArchProgram
  rate : ZT 1
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.columnTests r.movingInputs (movingOrder r.tailOrder) rate

def RestrictedColumnWitness.forms {y : PTm 1} (w : RestrictedColumnWitness y) : ProjectedFormWitness y :=
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  ⟨w.program.fromColumn r.movingInputs t w.rate, w.program.projected_tests r.movingInputs t w.rate w.bounds⟩

theorem rh_of_restricted_columns (a : RestrictedColumnWitness cutoff) (b : RestrictedColumnWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_projected_forms a.forms b.forms

#print axioms ArchProgram.projected_tests
#print axioms rh_of_restricted_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
