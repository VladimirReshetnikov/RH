import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionVolumeEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeForms

/-! Test the source diagram bound, chain height, index and auxiliary
forms directly. The corrected determinant uses the trace program's
column count, bounded here by the target dimension. -/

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
open TerminalRateClearing (denominator)
open TerminalRateVolumeForms (at_price)
open TerminalRateObservations (readings)

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def formTests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let b := (a.program S t).budget
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    readings a.traces r a.heights a.prior d a.extra ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    TerminalRateVolumeForms.tests S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
      b a.traces.columns

theorem volume_tests {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480) (right : S.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (h : Γ ⊢[PRAAx] a.formTests S t) :
    Γ ⊢[PRAAx] a.volumeTests S t := by
  dsimp only [formTests] at h
  ipra_rcases h as ⟨hB,levels,read,hp,full,localRows,money⟩
  let z := a.chart S t
  have ask := at_price S t a.logScale a.discriminant (a.demand S t) (z.extent (a.weights S t))
    (a.columns S t) (a.program S t).budget a.traces.columns left right sources large div hB money
  exact ipra_and [hB, levels, read, hp, full, localRows, ask]

end ArchProgram

structure FormWitness (y : PTm 1) where
  program : ArchProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.formTests r.movingInputs (movingOrder r.tailOrder)

def FormWitness.volume {y : PTm 1} (a : FormWitness y) : VolumeWitness y := by
  let r := (supplied y).actual cutoff y
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  exact ⟨a.program,a.program.volume_tests r.movingInputs (movingOrder r.tailOrder) left right
    (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ a.bounds⟩

theorem rh_of_forms (a : FormWitness cutoff) (b : FormWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_volume a.volume b.volume

#print axioms ArchProgram.volume_tests
#print axioms rh_of_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
