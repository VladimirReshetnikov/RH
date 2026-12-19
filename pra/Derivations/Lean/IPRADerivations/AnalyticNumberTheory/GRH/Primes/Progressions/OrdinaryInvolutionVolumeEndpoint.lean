import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionChainEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSelectedRange

/-! Ordinary RH via four signed estimates for the covolume, volume,
index and auxiliary rows. The selected rank bounds follow from
the same level tests used by the determinant comparison. -/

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
open TerminalActionComparison (Full selected_range)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalRateClearing (denominator)
open TerminalRateVolumeBalance (at_price)
open TerminalRateObservations (readings)

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def volumeTests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let b := (a.program S t).budget
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    readings a.traces r a.heights a.prior d a.extra ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    TerminalRateVolumeBalance.tests S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
      b (a.chart S t).auxiliary

theorem chain_tests {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (h : Γ ⊢[PRAAx] a.volumeTests S t) :
    Γ ⊢[PRAAx] a.chainTests S t := by
  dsimp only [volumeTests] at h
  ipra_rcases h as ⟨hB,levels,read,hp,full,localRows,money⟩
  let z := a.chart S t
  let B := base S cutoffCoordinate t
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  let scaled := a.full.scaled B
  have act := scaled.action_tests B (a.full.of_levels B a.levels (Full.six S _ t sources places) levels)
  have rank := selected_range S t a.logScale scaled.action sources places hB act
  have ask := at_price S t a.logScale a.discriminant (a.demand S t) (z.extent (a.weights S t))
    (a.columns S t) (a.program S t).budget z.auxiliary left right sources large div hB rank money
  exact ipra_and [hB, levels, read, hp, full, localRows, ask]

end ArchProgram

structure VolumeWitness (y : PTm 1) where
  program : ArchProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.volumeTests r.movingInputs (movingOrder r.tailOrder)

def VolumeWitness.chain {y : PTm 1} (a : VolumeWitness y) : ChainWitness y := by
  let r := (supplied y).actual cutoff y
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  exact ⟨a.program,a.program.chain_tests r.movingInputs (movingOrder r.tailOrder) left right
    (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ a.bounds⟩

theorem rh_of_volume (a : VolumeWitness cutoff) (b : VolumeWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_chain a.chain b.chain

#print axioms ArchProgram.chain_tests
#print axioms rh_of_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
