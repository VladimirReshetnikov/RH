import IPRADerivations.Core.Conjunction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalPair

/-! Use the two original theta packets with unit global correction
elements. Both signed finite fees remain charged at the actual
mesh. The unspent archimedean allowances must be nonnegative.
At marked primes the paired coefficient test replaces every
powered determinant test. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open TerminalJoinNearBound (base)
open TerminalRateClearing (exact_scale)
open TerminalTraceOne (observations allowances)

namespace IndexProgram

variable (g : IndexProgram) (S : PrimeRemainderPairedSourceConfiguration.Inputs)
  (t : PTm 1) (mask : PTm 2) (δ : ZB)

def pairTests :=
  let w := g.paired mask
  let b := w.program S t
  let a := b.seed
  let r := a.rank S t
  let q := a.liftPrice S t
  let prior := ((b.priced S t).fromColumn S t q.rate).prior
  le one g.logScale ⋏ g.full.levelTests (base S cutoffCoordinate t) g.levels ⋏
    observations g.lifts q g.traces r g.heights prior g.extra ⋏
    allowances g.heights prior ⋏ le one g.power ⋏ (w.traces.field r).full r ⋏
    g.pairCases S t mask δ ⋏ le g.traces.columns g.full.dimension

theorem residual_of_pair {Γ : List (Fm PTm 1)}
    (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] g.pairTests S t mask δ) :
    Γ ⊢[PRAAx] (g.paired mask).residualTests S t := by
  dsimp only [pairTests] at h
  ipra_rcases h as ⟨hB,levels,src,pos,hp,full,cases,width⟩
  let w := g.paired mask
  let b := w.program S t
  let a := b.seed
  let r := a.rank S t
  let q := a.liftPrice S t
  let prior := ((b.priced S t).fromColumn S t q.rate).prior
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (exact_scale S cutoffCoordinate t g.logScale sources.andE₁ sources.andE₂ places hB).andE₁
  have samples := TerminalTraceOne.lift g.lifts q g.traces r g.heights prior g.extra hd pos src
  have rk := TerminalTraceOne.rank g.lifts q w.traces r g.heights prior g.extra samples
  have hr : Γ ⊢[PRAAx] le r g.traces.columns := src.andE₂.andE₂.andE₂.andE₂.andE₁
  have rows := g.prime_cases_of_pair S t mask δ src.andE₁ hr rk cases
  have localRows := w.exceptions_of_cases S t left sources large hB src.andE₁ rows
  exact ipra_and [hB, levels, samples, hp, full, localRows, width]

end IndexProgram

structure PairWitness (y : PTm 1) where
  program : IndexProgram
  mask : PTm 2
  shift : ZB
  bounds :
    let r := (supplied y).actual cutoff y
    [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      program.pairTests r.movingInputs (movingOrder r.tailOrder) mask shift

def PairWitness.toLocal {y : PTm 1} (w : PairWitness y) : LocalWitness y := by
  let r := (supplied y).actual cutoff y
  let t := movingOrder r.tailOrder
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  exact ⟨w.program.paired w.mask,w.program.residual_of_pair r.movingInputs t w.mask w.shift left
    (r.supply_sources r.tailOrder) Prf.hyp0.andE₂.andE₂ w.bounds⟩

theorem rh_of_pair (a : PairWitness cutoff) (b : PairWitness (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_local a.toLocal b.toLocal

#print axioms IndexProgram.residual_of_pair
#print axioms rh_of_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
