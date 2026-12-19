import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLiftEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMultipliers

/-! The four sample rates are computed from the geometric programs.
The finite fees only use the chart, level and harmonic schedule, so
the two multiplier rates can be assigned after computing those fees.
The resulting sample bounds at the computed precision are required. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open TerminalActionComparison (Full)
open TerminalGeneratorProducer (Local)
open TerminalJoinNearBound (base)
open TerminalLiftMultipliers (gamma volume geometry balance)
open TerminalLiftSamples (Programs)
open TerminalLiftSettled (settled)
open TerminalRateObservations (Heights)

structure GeometricProgram where
  full : Full
  levels : Full.Levels
  logScale : PTm 1
  discriminant : PTm 1
  traces : TerminalTraceGram.Data 1
  heights : Heights
  extra : PTm 1
  localData : Local
  lifts : Programs

namespace GeometricProgram

variable (g : GeometricProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def seed : ArchProgram :=
  let z := ZT.ofNat (zero : PTm 1)
  ⟨g.full,g.levels,g.logScale,g.discriminant,g.traces,g.heights,g.extra,g.localData,⟨z,z,z,z⟩⟩

def priced : ArchProgram :=
  let a := g.seed
  let p := a.schedule S t
  let b := (a.program S t).budget
  {a with arch := {a.arch with
    gamma := gamma S t a.logScale b
    volume := volume S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t) b}}

def tests :=
  let a := g.seed
  let r := a.rank S t
  let c := g.traces.producer r g.localData
  let q := a.liftPrice S t
  let prior := ((g.priced S t).fromColumn S t q.rate).prior
  le one g.logScale ⋏ g.full.levelTests (base S cutoffCoordinate t) g.levels ⋏
    TerminalLiftSamples.tests g.lifts q g.traces r g.heights prior g.extra ⋏
    le one g.localData.power ⋏ (g.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    geometry S t g.logScale (a.columns S t) (a.program S t).budget g.traces.columns

theorem lift_tests {Γ : List (Fm PTm 1)}
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] g.tests S t) :
    Γ ⊢[PRAAx] (g.priced S t).liftTests S t g.lifts := by
  dsimp only [tests] at h
  ipra_rcases h as ⟨hB,levels,rows,hp,full,localRows,geom⟩
  let a := g.seed
  let p := a.schedule S t
  let u := monus g.traces.columns (a.rank S t)
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have paid := settled S cutoffCoordinate t g.logScale (a.disc S) p.mesh p.horizon u sources places hB
  have money := balance S t g.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
    (a.program S t).budget g.traces.columns u paid geom
  exact ipra_and [hB, levels, rows, hp, full, localRows, money]

end GeometricProgram

structure GeometryWitness (y : PTm 1) where
  program : GeometricProgram
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.tests r.movingInputs (movingOrder r.tailOrder)

def GeometryWitness.lifts {y : PTm 1} (w : GeometryWitness y) : LiftWitness y :=
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  ⟨w.program.priced r.movingInputs t,w.program.lifts,
    w.program.lift_tests r.movingInputs t (r.supply_sources r.tailOrder)
      Prf.hyp0.andE₂.andE₂ w.bounds⟩

theorem rh_of_geometry (a : GeometryWitness cutoff) (b : GeometryWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_lifts a.lifts b.lifts

#print axioms GeometricProgram.lift_tests
#print axioms rh_of_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
