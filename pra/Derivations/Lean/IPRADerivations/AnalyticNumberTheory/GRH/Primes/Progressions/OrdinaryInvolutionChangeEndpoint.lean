import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalChanges

/-! A two-sided determinant index bound at the original ordinary
cofinal chart. Global correction elements may be nontrivial. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (base)
open TerminalIndexSplit (Tables)

namespace IndexProgram

variable (g : IndexProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs)
  (t : PTm 1) (w : Tables)

def changeTests :=
  let v := g.withChanges w
  let b := v.program S t
  let a := b.seed
  let r := a.rank S t
  let q := a.liftPrice S t
  let prior := ((b.priced S t).fromColumn S t q.rate).prior
  le one g.logScale ⋏ g.full.levelTests (base S cutoffCoordinate t) g.levels ⋏
    TerminalLiftSamples.tests g.lifts q g.traces r g.heights prior g.extra ⋏
    le one g.power ⋏ (g.traces.field r).full r ⋏ g.changedCases S t w ⋏
    le g.traces.columns g.full.dimension

theorem residual_of_changes {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] g.changeTests S t w) :
    Γ ⊢[PRAAx] (g.withChanges w).residualTests S t := by
  dsimp only [changeTests] at h
  ipra_rcases h as ⟨hB,levels,src,hp,full,cases,width⟩
  let v := g.withChanges w
  let r := (v.program S t).seed.rank S t
  have hr : Γ ⊢[PRAAx] le r g.traces.columns := src.andE₂.andE₂.andE₂.andE₂.andE₁
  have rows := g.prime_cases_of_changes S t w src.andE₁ hr cases
  have localRows := v.exceptions_of_cases S t left sources large hB src.andE₁ rows
  exact ipra_and [hB, levels, src, hp, full, localRows, width]

end IndexProgram

structure ChangeWitness (y : PTm 1) where
  program : IndexProgram
  tables : Tables
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      program.changeTests r.movingInputs (movingOrder r.tailOrder) tables

def ChangeWitness.toLocal {y : PTm 1} (w : ChangeWitness y) : LocalWitness y := by
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  exact ⟨w.program.withChanges w.tables,w.program.residual_of_changes r.movingInputs t w.tables left
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂ w.bounds⟩

theorem rh_of_changes (a : ChangeWitness cutoff) (b : ChangeWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_local a.toLocal b.toLocal

#print axioms IndexProgram.residual_of_changes
#print axioms rh_of_changes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
