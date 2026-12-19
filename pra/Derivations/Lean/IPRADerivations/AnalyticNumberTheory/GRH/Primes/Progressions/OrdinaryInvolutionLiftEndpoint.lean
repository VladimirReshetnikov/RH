import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMassEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLedger

/-! Ordinary RH from local jet observations at every selected packet.
The level, logarithm mesh, rank and chart determine the price before
any of these observations are made. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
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
open TerminalJoinNearBound (base)
open TerminalLiftLedger (remaining projected)
open TerminalLiftSamples (Programs mass_tests)
open TerminalLiftSettled (settled)

namespace ArchProgram

variable (a : ArchProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def liftPrice :=
  let p := a.schedule S t
  TerminalLiftSettled.actual S cutoffCoordinate t a.logScale (a.disc S) p.mesh p.horizon

def liftTests (s : Programs) :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let q := a.liftPrice S t
  let b := (a.program S t).budget
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    TerminalLiftSamples.tests s q a.traces r a.heights (a.fromColumn S t q.rate).prior a.extra ⋏
    le one a.localData.power ⋏ (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    remaining S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t) b a.traces.columns

theorem mass_of_lifts {Γ : List (Fm PTm 1)} (s : Programs)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] a.liftTests S t s) :
    Γ ⊢[PRAAx] a.massTests S t (a.liftPrice S t).rate := by
  dsimp only [liftTests] at h
  ipra_rcases h as ⟨hB,levels,rows,hp,full,localRows,money⟩
  let p := a.schedule S t
  let q := a.liftPrice S t
  let u := monus a.traces.columns (a.rank S t)
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have paid := settled S cutoffCoordinate t a.logScale (a.disc S) p.mesh p.horizon u sources places hB
  have read := mass_tests s q a.traces (a.rank S t) a.heights (a.fromColumn S t q.rate).prior a.extra paid rows
  have balance := projected S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
    (a.program S t).budget a.traces.columns u paid money
  exact ipra_and [hB, levels, read, hp, full, localRows, balance]

end ArchProgram

structure LiftWitness (y : PTm 1) where
  program : ArchProgram
  lifts : Programs
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.liftTests r.movingInputs (movingOrder r.tailOrder) lifts

def LiftWitness.mass {y : PTm 1} (w : LiftWitness y) : MassWitness y :=
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  ⟨w.program,(w.program.liftPrice r.movingInputs t).rate,
    w.program.mass_of_lifts r.movingInputs t w.lifts (r.supply_sources r.tailOrder)
      Prf.hyp0.andE₂.andE₂ w.bounds⟩

theorem rh_of_lifts (a : LiftWitness cutoff) (b : LiftWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_mass a.mass b.mass

#print axioms ArchProgram.mass_of_lifts
#print axioms rh_of_lifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
