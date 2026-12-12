import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionGeneratorEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateObservations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSchedule

/-! Ordinary RH with computed trace radii and the cofinal price.
The level actions, reference observations, ranks, local tests and
balance against the corrected total are still required. The total
includes one numerator unit covering all four sampling margins. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open RHEndpointUnit (cutoff)
open TerminalActionComparison (Full)
open TerminalCorrectedHeight (Price)
open TerminalCorrectedPrice (demandAt)
open TerminalGainCofinalSource (data)
open TerminalGeneratorComparison (Plan)
open TerminalGeneratorProducer (Local)
open TerminalJoinNearBound (base)
open TerminalLocalHeight (Budget Chart)
open TerminalOrbitCeiling (selected target)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateBudget (rates padded affordable)
open TerminalRateObservations (Heights prior precision readings observations)
open TerminalRateSchedule (window price funded scheduled)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

structure RateProgram where
  full : Full
  levels : Full.Levels
  logScale : PTm 1
  exceptionPrime : PTm 1
  levelDen : PTm 1
  traces : TerminalTraceGram.Data 1
  heights : Heights
  extra : PTm 1
  localData : Local
  budget : Budget
  denominator : PTm 1

namespace RateProgram

def balance (z : Chart) (s : SourceData) (b : Budget) (r D : PTm 1) (t : ZT 1) (p : Price) :=
  b.fits ⋏ check s r D one p.divisor p.mesh p.horizon ((padded b).total z.auxiliary) t p.gain ⋏
    z.feesAt s D z.index p.mesh p.horizon b.index ⋏
    z.feesAt s D z.gamma p.mesh p.horizon b.gammaFinite ⋏
    z.feesAt s D z.volume p.mesh p.horizon b.volumeFinite

theorem payments (z : Chart) (s : SourceData) (b : Budget) (r D : PTm 1) (t : ZT 1) (p : Price)
    (fee : Γ ⊢[PRAAx] funded s (demandAt s z.combined r z.clearing D (z.extent s)) (z.extent s) p)
    (h : Γ ⊢[PRAAx] balance z s b r D t p) :
    Γ ⊢[PRAAx] (z.height s (padded b) D).payments r t p := by
  unfold funded at fee
  unfold balance at h
  ipra_rcases fee as ⟨hm,hl,paid,hj,loss,gain⟩
  ipra_rcases h as ⟨fit,ask,index,gamma,volume⟩
  exact z.payments s (padded b) D r t p hm hl paid hj loss gain fit ask index gamma volume

variable (a : RateProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def columns := (a.full.scaled (base S cutoffCoordinate t)).action.stack.columns
def rank := selected S t a.logScale (a.columns S t)
def weights := data S cutoffCoordinate t a.logScale a.exceptionPrime

def plan : Plan :=
  let r := a.rank S t
  let u := monus a.traces.columns r
  let z := (a.traces.producer r a.localData).chart r
  let s := a.weights S t
  let A := demandAt s z.combined r z.clearing a.denominator (z.extent s)
  ⟨a.full,a.levels,a.logScale,a.exceptionPrime,a.traces,prior a.heights a.budget a.denominator u,
    precision a.traces r a.heights a.budget a.denominator a.extra,rates a.budget a.denominator u,
    a.localData,padded a.budget,a.denominator,
    price S cutoffCoordinate t a.logScale a.exceptionPrime a.levelDen A (z.extent s)⟩

def tests :=
  let r := a.rank S t
  let s := a.weights S t
  let c := a.traces.producer r a.localData
  let goal := target S t a.logScale (a.columns S t) zero zero zero
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏ window s ⋏
    readings a.traces r a.heights a.budget a.denominator a.extra ⋏
    le one a.localData.power ⋏ le one a.denominator ⋏ (a.traces.field r).full r ⋏
    c.localTests r s ⋏ balance (c.chart r) s a.budget r a.denominator goal (a.plan S t).price

theorem requirements
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] a.tests S t) :
    Γ ⊢[PRAAx] (a.plan S t).requirements S t := by
  let r := a.rank S t
  let s := a.weights S t
  let c := a.traces.producer r a.localData
  let z := c.chart r
  let goal := target S t a.logScale (a.columns S t) zero zero zero
  dsimp only [tests] at h
  ipra_rcases h as ⟨hm,levels,range,read,hp,hD,full,localRows,money⟩
  have rows := observations a.traces r a.heights a.budget a.denominator a.extra hD read
  have fits := affordable c a.budget a.denominator r hD
  have fee := scheduled S cutoffCoordinate t a.logScale a.exceptionPrime a.levelDen
    (demandAt s z.combined r z.clearing a.denominator (z.extent s)) (z.extent s)
    left right sources large hm range
  have paid := payments z s a.budget r a.denominator goal (a.plan S t).price fee money
  exact .andI hm (.andI levels (.andI range.andE₁ (.andI rows (.andI hp (.andI hD
    (.andI full (.andI fits (.andI localRows paid))))))))

end RateProgram

structure RateWitness (y : PTm 1) where
  program : RateProgram
  bounds :
    let r := (ordinary y).actual cutoff y
    [r.cofinalGuard r.tailOrder] ⊢[PRAAx] program.tests r.movingInputs (movingOrder r.tailOrder)

def RateWitness.generator {y : PTm 1} (a : RateWitness y) : GeneratorWitness y := by
  let r := (ordinary y).actual cutoff y
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  exact ⟨a.program.plan r.movingInputs (movingOrder r.tailOrder),
    a.program.requirements _ _ left right (r.cofinal_source r.tailOrder)
      (r.cofinal_large r.tailOrder) a.bounds⟩

theorem rh_of_rates (a : RateWitness cutoff) (b : RateWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_generators a.generator b.generator

#print axioms RateProgram.payments
#print axioms RateProgram.requirements
#print axioms rh_of_rates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
