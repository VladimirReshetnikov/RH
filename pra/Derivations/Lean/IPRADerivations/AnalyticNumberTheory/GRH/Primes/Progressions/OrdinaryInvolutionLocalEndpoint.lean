import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionEffectiveEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardChoice

/-! The ordinary witness supplies its basis and replacement determinant
bounds only where the standard integral action test fails. Updating
the basis leaves the selected rank, clocks and analytic prices unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (base)
open TerminalStandardBasis (chosen exceptions reduce)

namespace IndexProgram

variable (g : IndexProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def withStandard : IndexProgram :=
  let a := (g.program S t).seed
  let z := a.chart S t
  let B := chosen (g.sourceData S t) g.power (g.translatesAt S t) g.orbitSize
    (a.rank S t) z.auxiliary g.gamma g.volume z.A z.degree g.basis
  {g with basis := B}

def localExceptions :=
  let a := (g.program S t).seed
  let z := a.chart S t
  let w := g.sourceData S t
  exceptions w g.power (g.translatesAt S t) g.orbitSize (a.rank S t) z.auxiliary
    g.gamma g.volume z.A z.degree g.basis (z.extent w) (var 0)

def residualTests :=
  let b := g.program S t
  let a := b.seed
  let r := a.rank S t
  let q := a.liftPrice S t
  let prior := ((b.priced S t).fromColumn S t q.rate).prior
  le one g.logScale ⋏ g.full.levelTests (base S cutoffCoordinate t) g.levels ⋏
    TerminalLiftSamples.tests g.lifts q g.traces r g.heights prior g.extra ⋏
    le one g.power ⋏ (g.traces.field r).full r ⋏ g.localExceptions S t ⋏
    le g.traces.columns g.full.dimension

theorem complete_bases {Γ : List (Fm PTm 1)}
    (h : Γ ⊢[PRAAx] g.residualTests S t) :
    Γ ⊢[PRAAx] (g.withStandard S t).effectiveTests S t := by
  dsimp only [residualTests] at h
  ipra_rcases h as ⟨hB,levels,rows,hp,full,ex,width⟩
  have cols := reduce _ _ _ _ _ _ _ _ _ _ _ _ _ ex
  exact ipra_and [hB, levels, rows, hp, full, cols, width]

end IndexProgram

structure LocalWitness (y : PTm 1) where
  program : IndexProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.residualTests r.movingInputs (movingOrder r.tailOrder)

def LocalWitness.effective {y : PTm 1} (a : LocalWitness y) : EffectiveWitness y := by
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  exact ⟨a.program.withStandard r.movingInputs t,a.program.complete_bases r.movingInputs t a.bounds⟩

theorem rh_of_local (a : LocalWitness cutoff) (b : LocalWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_effective a.effective b.effective

#print axioms IndexProgram.complete_bases
#print axioms rh_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
