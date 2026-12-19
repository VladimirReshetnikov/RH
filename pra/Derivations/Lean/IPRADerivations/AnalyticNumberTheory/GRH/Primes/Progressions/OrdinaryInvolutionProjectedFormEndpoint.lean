import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionVolumeEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeForms

/-! The covolume bound may include the projector and class factor
x^99 for each selected column. These terms are charged only in the
comparison. The matrix and the observation precision are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (base)
open TerminalRateClearing (denominator)
open TerminalRateVolumeForms (projected_at_price)
open TerminalRateObservations (readings)

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def projectedFormTests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let b := (a.program S t).budget
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    readings a.traces r a.heights a.prior d a.extra ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    TerminalRateVolumeForms.projectedTests S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
      b a.traces.columns

end ArchProgram

structure ProjectedFormWitness (y : PTm 1) where
  program : ArchProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.projectedFormTests r.movingInputs (movingOrder r.tailOrder)

def ProjectedFormWitness.volume {y : PTm 1} (w : ProjectedFormWitness y) : VolumeWitness y := by
  let r := (supplied y).actual cutoff y
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  let a := w.program
  let z := a.chart S t
  have left : S.leftModulus = num 18480 := by
    simp only [S,movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : S.rightModulus = one := by
    simp only [S,movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  refine ⟨a, ?_⟩
  change [r.supplyGuard r.tailOrder] ⊢[PRAAx] a.volumeTests S t
  have h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] a.projectedFormTests S t := w.bounds
  dsimp only [ArchProgram.projectedFormTests] at h
  ipra_rcases h as ⟨hB,levels,read,hp,full,localRows,money⟩
  have ask := projected_at_price S t a.logScale a.discriminant (a.demand S t) (z.extent (a.weights S t))
    (a.columns S t) (a.program S t).budget a.traces.columns left right (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ hB money
  exact ipra_and [hB, levels, read, hp, full, localRows, ask]

theorem rh_of_projected_forms (a : ProjectedFormWitness cutoff) (b : ProjectedFormWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_volume a.volume b.volume

#print axioms rh_of_projected_forms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
