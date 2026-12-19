import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionWeylEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassReadings

/-! The restricted chain uses the sum of the coefficient
sizes. The allowance above the original exponent x^60 covers a
factor of two in comparing complex absolute value to coordinate
sum and one rounding allowance. -/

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

def massTests :=
  let r := a.rank S t
  let c := a.traces.producer r a.localData
  let p := a.schedule S t
  let d := denominator S cutoffCoordinate t a.logScale
  let b := (a.program S t).budget
  le one a.logScale ⋏ a.full.levelTests (base S cutoffCoordinate t) a.levels ⋏
    TerminalRestrictedMassReadings.tests a.traces r a.heights (a.fromColumn S t C).prior d a.extra
      (pw cutoffCoordinate (num 99)) (succ (succ (pw cutoffCoordinate (num 60)))) C ⋏ le one a.localData.power ⋏
    (a.traces.field r).full r ⋏ c.localTests r (a.weights S t) ⋏
    TerminalRateProjectedColumn.tests S t a.logScale (a.disc S) p.mesh p.horizon (a.columns S t)
      b a.traces.columns C

theorem weyl_of_mass {Γ : List (Fm PTm 1)}
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] a.massTests S t C) :
    Γ ⊢[PRAAx] a.weylTests S t C := by
  dsimp only [massTests] at h
  ipra_rcases h as ⟨hB,levels,rows,hp,full,localRows,money⟩
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (exact_scale S cutoffCoordinate t a.logScale sources.andE₁ sources.andE₂ places hB).andE₁
  have read := TerminalRestrictedMassReadings.observations a.traces (a.rank S t) a.heights
    (a.fromColumn S t C).prior (denominator S cutoffCoordinate t a.logScale) a.extra
    (pw cutoffCoordinate (num 99)) (succ (succ (pw cutoffCoordinate (num 60)))) C hd rows
  exact ipra_and [hB, levels, read, hp, full, localRows, money]

end ArchProgram

structure MassWitness (y : PTm 1) where
  program : ArchProgram
  rate : ZT 1
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] program.massTests r.movingInputs (movingOrder r.tailOrder) rate

def MassWitness.weyl {y : PTm 1} (w : MassWitness y) : WeylWitness y :=
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  ⟨w.program,w.rate,w.program.weyl_of_mass r.movingInputs t w.rate (r.supply_sources r.tailOrder)
    Prf.hyp0.andE₂.andE₂ w.bounds⟩

theorem rh_of_mass (a : MassWitness cutoff) (b : MassWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_weyl a.weyl b.weyl

#print axioms ArchProgram.weyl_of_mass
#print axioms rh_of_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
