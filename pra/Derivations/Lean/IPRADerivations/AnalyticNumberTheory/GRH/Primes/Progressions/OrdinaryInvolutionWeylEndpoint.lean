import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRestrictedColumnEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedReadings

/-! Ordinary RH using squared Weyl energy estimates for unprojected
translated chains on the two actual source tables. The price and
Hadamard bound for the selected Gram columns are derived internally. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (base)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalRateClearing (denominator exact_scale)

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) (C : ZT 1)

def weylTests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let b := (a.program S t).budget
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    TerminalRestrictedReadings.tests a.traces r a.heights (a.fromColumn S t C).prior d a.extra
      (pw cutoffCoordinate (num 99)) C ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    TerminalRateProjectedColumn.tests S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
      b a.traces.columns C

theorem column_tests {Γ : List (Fm PTm 1)}
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] a.weylTests S t C) :
    Γ ⊢[PRAAx] a.columnTests S t C := by
  dsimp only [weylTests] at h
  ipra_rcases h as ⟨hB,levels,rows,hp,full,localRows,money⟩
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (exact_scale S cutoffCoordinate t a.logScale sources.andE₁ sources.andE₂ places hB).andE₁
  have read := TerminalRestrictedReadings.observations a.traces (a.rank S t) a.heights
    (a.fromColumn S t C).prior (denominator S cutoffCoordinate t a.logScale) a.extra
    (pw cutoffCoordinate (num 99)) C rfl hd rows
  exact ipra_and [hB, levels, read, hp, full, localRows, money]

end ArchProgram

structure WeylWitness (y : PTm 1) where
  program : ArchProgram
  rate : ZT 1
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.weylTests r.movingInputs (movingOrder r.tailOrder) rate

def WeylWitness.restricted {y : PTm 1} (w : WeylWitness y) : RestrictedColumnWitness y :=
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  ⟨w.program,w.rate,w.program.column_tests r.movingInputs t w.rate (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ w.bounds⟩

theorem rh_of_weyl (a : WeylWitness cutoff) (b : WeylWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_restricted_columns a.restricted b.restricted

#print axioms ArchProgram.column_tests
#print axioms rh_of_weyl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
