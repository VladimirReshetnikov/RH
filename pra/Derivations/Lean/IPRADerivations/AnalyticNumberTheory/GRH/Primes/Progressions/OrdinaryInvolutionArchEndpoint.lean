import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLevelEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateExactFees

/-! Ordinary RH from determinant observations, local tests and a
comparison with the diagram prices. Choose the four archimedean
bounds first. The logarithm schedule does not use any of the three
finite fees computed at its mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open TerminalActionComparison (Full)
open TerminalCorrectedPrice (demandAt)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGeneratorProducer (Local)
open TerminalJoinNearBound (base)
open TerminalLocalHeight (Budget)
open TerminalOrbitCeiling (selected)
open TerminalRateArchSchedule (balance at_price)
open TerminalRateBudget (padded)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch budget paid)
open TerminalRateLevel (normalize)
open TerminalRateObservations (Heights readings)
open TerminalRateSchedule (price)

structure ArchProgram where
  full : Full
  levels : Full.Levels
  logScale : PTm 1
  discriminant : PTm 1
  traces : TerminalTraceGram.Data 1
  heights : Heights
  extra : PTm 1
  localData : Local
  arch : Arch

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def columns := (a.full.scaled (base S cutoffCoordinate t)).action.stack.columns
def rank := selected S t a.logScale (a.columns S t)
def chart := (a.traces.producer (a.rank S t) a.localData).chart (a.rank S t)
def disc := normalize S cutoffCoordinate a.discriminant
def weights := data S cutoffCoordinate t a.logScale (level S cutoffCoordinate t (a.disc S))

/-- Only the original four exponents occur in the trace readings. -/
def prior : Budget :=
  let zeroZ := ZT.ofNat (zero : PTm 1)
  ⟨a.arch.covolume,a.arch.short,a.arch.gamma,a.arch.volume,zeroZ,zeroZ,zeroZ,a.arch.gamma,a.arch.volume⟩

def demand :=
  let z := a.chart S t
  let s := a.weights S t
  demandAt s z.combined (a.rank S t) z.clearing (denominator S cutoffCoordinate t a.logScale) (z.extent s)

def schedule :=
  let p := level S cutoffCoordinate t (a.disc S)
  price S cutoffCoordinate t a.logScale p (a.disc S) (a.demand S t) ((a.chart S t).extent (a.weights S t))

def program : LevelProgram :=
  let d := denominator S cutoffCoordinate t a.logScale
  let p := a.schedule S t
  let b := budget a.arch (a.chart S t) (a.weights S t) d p.mesh p.horizon
  ⟨a.full,a.levels,a.logScale,a.discriminant,a.traces,a.heights,a.extra,a.localData,b,d⟩

def tests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let cost := (padded (a.program S t).budget).total (a.chart S t).auxiliary
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    readings a.traces r a.heights a.prior d a.extra ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    balance S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t) cost

theorem level_tests {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (h : Γ ⊢[PRAAx] a.tests S t) :
    Γ ⊢[PRAAx] (a.program S t).tests S t := by
  dsimp only [tests] at h
  ipra_rcases h as ⟨hB,levels,read,hp,full,localRows,money⟩
  let z := a.chart S t
  let s := a.weights S t
  let d := denominator S cutoffCoordinate t a.logScale
  let p := a.schedule S t
  let cost := (padded (a.program S t).budget).total z.auxiliary
  have fees := paid a.arch z s d p.mesh p.horizon read.andE₁ hp
  have ask := at_price S t a.logScale a.discriminant (a.demand S t) (z.extent s) (a.columns S t)
    cost left right sources large div hB money
  exact .andI hB (.andI levels (.andI read (.andI hp (.andI ask.andE₁ (.andI full
    (.andI localRows (.andI fees.andE₁ (.andI ask.andE₂ fees.andE₂))))))))

end ArchProgram

structure ArchWitness (y : PTm 1) where
  program : ArchProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.tests r.movingInputs (movingOrder r.tailOrder)

def ArchWitness.levels {y : PTm 1} (a : ArchWitness y) : LevelWitness y := by
  let r := (supplied y).actual cutoff y
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  exact ⟨a.program.program r.movingInputs (movingOrder r.tailOrder),
    a.program.level_tests _ _ left right (r.supply_sources r.tailOrder)
      Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ a.bounds⟩

theorem rh_of_arch (a : ArchWitness cutoff) (b : ArchWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_levels a.levels b.levels

#print axioms ArchProgram.level_tests
#print axioms rh_of_arch

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
