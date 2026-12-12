import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionOrbitEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceAction

/-! Ordinary RH from the trace comparisons at both levels and
a corrected height bound. The rank and the price refer to the
same columns as in the projected orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open TerminalActionComparison (Full stack_checks)
open TerminalJoinNearBound (base)
open TerminalOrbitCeiling (selected target)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)

structure TraceProgram where
  full : Full
  P : PTm 1
  Q : PTm 1
  leftModel : PTm 1
  rightModel : PTm 1
  norm : TerminalCorrectedHeight.Data
  price : TerminalCorrectedHeight.Price
  logScale : PTm 1

def TraceProgram.checks (a : TraceProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) :=
  let B := base S cutoffCoordinate t
  let cols := (a.full.scaled B).action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  le one a.logScale ⋏ a.full.traceTests B a.P a.Q a.leftModel a.rightModel ⋏ a.norm.checks r b a.price

structure TraceWitness (y : PTm 1) where
  data : TraceProgram
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx] data.checks r.movingInputs (movingOrder r.tailOrder)

def TraceWitness.orbit {y : PTm 1} (w : TraceWitness y) : OrbitWitness y := by
  let a := w.data
  let q := (ordinary y).actual cutoff y
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := base S cutoffCoordinate t
  let full := a.full.scaled B
  let z := full.action.stack
  let r := selected S t a.logScale z.columns
  let b := target S t a.logScale z.columns zero zero zero
  refine ⟨z.columns,a.norm.height r,a.logScale,zero,zero,zero,?_⟩
  have sources := q.cofinal_source q.tailOrder
  have large := q.cofinal_large q.tailOrder
  have h := w.bounds
  dsimp only [TraceProgram.checks] at h
  ipra_rcases h as ⟨hm,levels,tests⟩
  have test := a.full.of_traces B a.P a.Q a.leftModel a.rightModel
    (Full.six S _ t sources large) levels
  have act := full.action_tests B test
  have obs := SpreadProjectorOrbit.orbit S cutoffCoordinate t a.logScale z.coordinates z.entry
    z.reference z.perm z.inverse z.lastGroup z.dimension z.blocks z.interior z.factors
    z.scale z.parameter sources.andE₁ sources.andE₂ large (stack_checks S t _ _ act)
  exact .andI hm (.andI obs (a.norm.estimates r b a.price tests))

theorem rh_of_traces (a : TraceWitness cutoff) (b : TraceWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_orbit_comparisons a.orbit b.orbit

#print axioms TraceWitness.orbit
#print axioms rh_of_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
