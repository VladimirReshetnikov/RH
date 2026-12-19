import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionDirectionEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateChainBalance

/-! A sufficient ordinary RH balance without diagram sums. It uses
the jet at the excess length, the unit column and the exceptional-prime
log, forgoing at most the certified cubic-log surplus. -/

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
open TerminalJoinNearBound (base)
open TerminalRateBudget (padded)
open TerminalRateClearing (denominator)
open TerminalRateChainBalance (balance at_price)
open TerminalRateObservations (readings)

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def chainTests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let cost := (padded (a.program S t).budget).total (a.chart S t).auxiliary
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    readings a.traces r a.heights a.prior d a.extra ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    balance S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t) cost zero

theorem direction_tests {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (h : Γ ⊢[PRAAx] a.chainTests S t) :
    Γ ⊢[PRAAx] a.directionTests S t := by
  dsimp only [chainTests] at h
  ipra_rcases h as ⟨hB,levels,read,hp,full,localRows,money⟩
  let z := a.chart S t
  let cost := (padded (a.program S t).budget).total z.auxiliary
  have ask := at_price S t a.logScale a.discriminant (a.demand S t) (z.extent (a.weights S t))
    (a.columns S t) cost zero left sources large div hB (zero_le _) money
  exact ipra_and [hB, levels, read, hp, full, localRows, ask]

end ArchProgram

structure ChainWitness (y : PTm 1) where
  program : ArchProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.chainTests r.movingInputs (movingOrder r.tailOrder)

def ChainWitness.direction {y : PTm 1} (a : ChainWitness y) : DirectionWitness y := by
  let r := (supplied y).actual cutoff y
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  exact ⟨a.program,a.program.direction_tests r.movingInputs (movingOrder r.tailOrder) left (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ a.bounds⟩

theorem rh_of_chain (a : ChainWitness cutoff) (b : ChainWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_direction a.direction b.direction

#print axioms ArchProgram.direction_tests
#print axioms rh_of_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
