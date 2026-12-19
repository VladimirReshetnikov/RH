import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionIndexSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEffectiveColumns

/-! Ordinary determinant comparison via effective local column tests.
Each prime uses the actual unweighted index exponent, the same action
power and a nonsingular rational lattice. Only nonzero replacement
determinants need valuation bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open SpreadGreedyScalar (translates)
open SpreadRamifiedOrbit (count)
open TerminalJoinNearBound (base)

namespace IndexProgram

variable (g : IndexProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def orbitSize := count g.full.blocks (succ g.full.interior) g.full.factors

def translatesAt :=
  let k := count g.full.blocks g.full.interior g.full.factors
  translates S cutoffCoordinate t g.logScale g.full.dimension k

def columnsAt (r : PTm 1) :=
  let c := g.traces.producer r (g.localData S t)
  let z := c.chart r
  let w := g.sourceData S t
  TerminalEffectiveColumns.tests w g.power (g.translatesAt S t) g.orbitSize r z.auxiliary
    g.gamma g.volume z.A z.degree g.basis (z.extent w) (var 0)

def effectiveTests :=
  let b := g.program S t
  let a := b.seed
  let r := a.rank S t
  let q := a.liftPrice S t
  let prior := ((b.priced S t).fromColumn S t q.rate).prior
  le one g.logScale ⋏ g.full.levelTests (base S cutoffCoordinate t) g.levels ⋏
    TerminalLiftSamples.tests g.lifts q g.traces r g.heights prior g.extra ⋏
    le one g.power ⋏ (g.traces.field r).full r ⋏ g.columnsAt S t r ⋏
    le g.traces.columns g.full.dimension

theorem covered_tests {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (h : Γ ⊢[PRAAx] g.effectiveTests S t) :
    Γ ⊢[PRAAx] g.tests S t := by
  dsimp only [effectiveTests] at h
  ipra_rcases h as ⟨hB,levels,rows,hp,full,cols,width⟩
  have cap := g.covers S t left sources large div hB levels
  have places := TerminalEffectiveColumns.checked _ _ _ _ _ _ _ _ _ _ _ _ _ cap cols
  exact ipra_and [hB, levels, rows, hp, full, places, width]

end IndexProgram

structure EffectiveWitness (y : PTm 1) where
  program : IndexProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.effectiveTests r.movingInputs (movingOrder r.tailOrder)

def EffectiveWitness.index {y : PTm 1} (w : EffectiveWitness y) : IndexWitness y := by
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  exact ⟨w.program,w.program.covered_tests r.movingInputs t left (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ w.bounds⟩

theorem rh_of_effective (a : EffectiveWitness cutoff) (b : EffectiveWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_index a.index b.index

#print axioms IndexProgram.covered_tests
#print axioms rh_of_effective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
