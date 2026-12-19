import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionGeometryEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexAssigned

/-! Compute the finite index table before choosing the logarithm
schedule, using the selected level and the actual ramified orbit.
The local lattice tests use this particular table. Its cost and
the four archimedean prices are discharged internally. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open TerminalActionComparison (Full)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGeneratorProducer (Local)
open TerminalIndexCofinal (copies paid)
open TerminalIndexTable (table assigned)
open TerminalJoinNearBound (base)
open TerminalLiftSamples (Programs)
open TerminalRateObservations (Heights)
open TerminalSourceGain (scale)

structure IndexProgram where
  full : Full
  levels : Full.Levels
  logScale : PTm 1
  discriminant : PTm 1
  traces : TerminalTraceGram.Data 1
  heights : Heights
  extra : PTm 1
  power : PTm 1
  basis : PTm 2
  gamma : ZB
  volume : ZB
  lifts : Programs

namespace IndexProgram

variable (g : IndexProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def sourceData :=
  let x := cutoffCoordinate
  data S x t g.logScale (level S x t (TerminalRateLevel.normalize S x g.discriminant))

def multiplicity :=
  let a := (g.full.scaled (base S cutoffCoordinate t)).action.stack.columns
  copies S t g.logScale a

def localData : Local :=
  ⟨g.power,g.basis,table (g.sourceData S t) g.power (g.multiplicity S t),g.gamma,g.volume⟩

def program : GeometricProgram :=
  ⟨g.full,g.levels,g.logScale,g.discriminant,g.traces,g.heights,g.extra,g.localData S t,g.lifts⟩

def tests :=
  let b := g.program S t
  let a := b.seed
  let r := a.rank S t
  let c := g.traces.producer r (g.localData S t)
  let q := a.liftPrice S t
  let prior := ((b.priced S t).fromColumn S t q.rate).prior
  le one g.logScale ⋏ g.full.levelTests (base S cutoffCoordinate t) g.levels ⋏
    TerminalLiftSamples.tests g.lifts q g.traces r g.heights prior g.extra ⋏
    le one g.power ⋏ (g.traces.field r).full r ⋏ c.localTests r (g.sourceData S t) ⋏
    le g.traces.columns g.full.dimension

theorem geometry_tests {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (h : Γ ⊢[PRAAx] g.tests S t) :
    Γ ⊢[PRAAx] (g.program S t).tests S t := by
  dsimp only [tests] at h
  ipra_rcases h as ⟨hB,levels,rows,hp,full,localRows,width⟩
  let a := (g.program S t).seed
  let z := a.chart S t
  let w := g.sourceData S t
  have hF : Γ ⊢[PRAAx] le one w.baseLogDen := factorial_positive _
  have hD : Γ ⊢[PRAAx] le one (scale w) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive w.far))
      (Common.one_le_mul _ _ hF hF)
  have bounds := assigned w g.power (g.multiplicity S t) z.degree (z.extent w) hD
  have clear : Γ ⊢[PRAAx] le one z.clearing := Common.one_le_mul _ _ rows.andE₁ hp
  have money := paid S t g.logScale g.discriminant (a.demand S t) (z.extent w) (a.columns S t) z
    left right sources large div hB clear bounds
  exact ipra_and [hB, levels, rows, hp, full, localRows, money, width]

end IndexProgram

structure IndexWitness (y : PTm 1) where
  program : IndexProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.tests r.movingInputs (movingOrder r.tailOrder)

def IndexWitness.geometry {y : PTm 1} (w : IndexWitness y) : GeometryWitness y := by
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  exact ⟨w.program.program r.movingInputs t,w.program.geometry_tests _ _ left right
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ w.bounds⟩

theorem rh_of_index (a : IndexWitness cutoff) (b : IndexWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_geometry a.geometry b.geometry

#print axioms IndexProgram.geometry_tests
#print axioms rh_of_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
