import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRateEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionSupplyEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateLevel

/-! Ordinary RH at the computed exceptional prime. Both signs of the
finite-prime accounting and the common mesh use this very level.
The determinant data, trace comparisons and remaining balance must
still be constructed at that level. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open TerminalActionComparison (Full)
open TerminalGainArchCofinal (level)
open TerminalGeneratorProducer (Local)
open TerminalJoinNearBound (base)
open TerminalLocalHeight (Budget)
open TerminalOrbitCeiling (target)
open TerminalRateLevel (normalize)
open TerminalRateObservations (Heights readings)

structure LevelProgram where
  full : Full
  levels : Full.Levels
  logScale : PTm 1
  discriminant : PTm 1
  traces : TerminalTraceGram.Data 1
  heights : Heights
  extra : PTm 1
  localData : Local
  budget : Budget
  denominator : PTm 1

namespace LevelProgram

variable (a : LevelProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def rates : RateProgram :=
  let D := normalize S cutoffCoordinate a.discriminant
  let p := level S cutoffCoordinate t D
  ⟨a.full,a.levels,a.logScale,p,D,a.traces,a.heights,a.extra,a.localData,a.budget,a.denominator⟩

def tests :=
  let b := a.rates S t
  let r := b.rank S t
  let s := b.weights S t
  let c := a.traces.producer r a.localData
  let goal := target S t a.logScale (b.columns S t) zero zero zero
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    readings a.traces r a.heights a.budget a.denominator a.extra ⋏
    le one a.localData.power ⋏ le one a.denominator ⋏ (a.traces.field r).full r ⋏
    c.localTests r s ⋏ RateProgram.balance (c.chart r) s a.budget r a.denominator goal (b.plan S t).price

theorem rate_tests {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (h : Γ ⊢[PRAAx] a.tests S t) :
    Γ ⊢[PRAAx] (a.rates S t).tests S t := by
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have chosen := TerminalRateLevel.choose S cutoffCoordinate t a.logScale a.discriminant
    sources.andE₁ sources.andE₂ large orig div
  have window := chosen.andE₂.andE₂.andE₂
  exact ipra_and [h.andE₁, h.andE₂.andE₁, window, h.andE₂.andE₂]

theorem at_request (r : Request) (u : PTm 1)
    (h : [r.supplyGuard u] ⊢[PRAAx] a.tests r.movingInputs (movingOrder u)) :
    [r.supplyGuard u] ⊢[PRAAx] le one a.logScale ⋏
      ScalarElevenCofinal.scalarAtCutoff11 r.movingInputs (movingOrder u) a.logScale := by
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  let b := a.rates r.movingInputs (movingOrder u)
  have src := r.supply_sources u
  have large := r.supply_large u
  have tests := a.rate_tests _ _ left src Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁ h
  have ready := b.requirements _ _ left right src large tests
  exact (b.plan r.movingInputs (movingOrder u)).scalar _ _ src large ready

end LevelProgram

structure LevelWitness (y : PTm 1) where
  program : LevelProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.tests r.movingInputs (movingOrder r.tailOrder)

theorem LevelWitness.estimate {y : PTm 1} (a : LevelWitness y) :
    suppliedEstimate y a.program.logScale :=
  a.program.at_request ((supplied y).actual cutoff y) _ a.bounds

theorem rh_of_levels (a : LevelWitness cutoff) (b : LevelWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied _ _ a.estimate b.estimate

#print axioms LevelProgram.rate_tests
#print axioms LevelProgram.at_request
#print axioms rh_of_levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
