import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbitRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCofinal

/-! # The ordinary lift dimensions from the translated columns

The greedy algorithm charges its actual number of steps at the full source
width. Its target dimension and accepted rank also bound the size of every
auxiliary completion, uniformly in the prime used for the local test. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalFullRankSolver (fullColumns)
open SpreadRamifiedIndex (OrbitWitness)
open SpreadSelectionCount (le_step_count)
open TerminalIndexCofinal (copiesAt)
open TerminalJoinNearBound (base farCutoff baseLogNum baseLogDen rankFraction)
open TerminalLongFormBudget (rankFactor completion_budget)

def liftRanks (q : Request) (w : OrbitWitness) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let d := w.maps.width
  let r := w.selectedRank s t I
  let v := w.frame.trace.columns
  let τ := w.scheduledSteps s t I
  let K := rankFactor (farCutoff s cutoffCoordinate t) (base s cutoffCoordinate t)
  le one w.M ⋏ le one d ⋏ le one r ⋏ le r v ⋏ rankFraction s cutoffCoordinate t r v ⋏
    le one w.frame.power ⋏ le (τ*d) (copiesAt s t w.M v d) ⋏
    le (K*monus v r) r ⋏ le (monus v r) (quo v (K+one))

def orbitAt (q : Request) (w : OrbitWitness) :=
  w.orbitData q.movingInputs (movingOrder q.tailOrder) (fieldDiscriminant q.movingInputs)

theorem ranks_at_orbit (q : Request) (w : OrbitWitness)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] orbitAt q w ⟶ liftRanks q w := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let d := w.maps.width
  let r := w.selectedRank s t I
  let v := w.frame.trace.columns
  let τ := w.scheduledSteps s t I
  let K := rankFactor (farCutoff s cutoffCoordinate t) (base s cutoffCoordinate t)
  have disc := field_of_supply q q.tailOrder hN
  have src := q.supply_sources q.tailOrder
  have guard : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  ipra_enter [orbit] with [disc,src,guard]
  have sel := (w.selection_with_graph s t I (query_modulus q) src
    guard.andE₂.andE₂ guard.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁) orbit).andE₁
  have fit : [orbitAt q w,q.supplyGuard q.tailOrder] ⊢[PRAAx] le (K*v) ((K+one)*r) := sel.andE₁
  have rv : [orbitAt q w,q.supplyGuard q.tailOrder] ⊢[PRAAx] le r v := sel.andE₂.andE₂.andE₂
  have hd : [orbitAt q w,q.supplyGuard q.tailOrder] ⊢[PRAAx] le one d :=
    orbit.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  have allowed := le_step_count v d (baseLogNum s cutoffCoordinate t w.M)
    (baseLogDen s cutoffCoordinate t w.M) τ hd (factorial_positive _) sel.andE₂.andE₁
  have gap : [orbitAt q w,q.supplyGuard q.tailOrder] ⊢[PRAAx] le (K*monus v r) r := by
    ipra_le sl fit with 𝔞 K*natEq (eq_add_of_le rv)
  have aux : [orbitAt q w,q.supplyGuard q.tailOrder] ⊢[PRAAx] le ((K+one)*monus v r) v :=
    le_congr (Common.mul_one_right _) (Common.mul_one_right _)
      (completion_budget (farCutoff s cutoffCoordinate t) (base s cutoffCoordinate t) one r v rv fit)
  exact .andI orbit.andE₁.andE₁ (.andI hd (.andI sel.andE₂.andE₂.andE₁ (.andI rv (.andI fit
    (.andI orbit.andE₁.andE₂.andE₁ (.andI (mul_le_mul_right d allowed) (.andI gap
      (Division.le_quo_of_mul_le (Common.pos_of_one_le (le_add_left one K)) aux))))))))

theorem lift_ranks_of_orbit (q : Request) (w : OrbitWitness)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (orbit : [q.supplyGuard q.tailOrder] ⊢[PRAAx] w.orbitData q.movingInputs
      (movingOrder q.tailOrder) (fieldDiscriminant q.movingInputs)) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] liftRanks q w :=
  (ranks_at_orbit q w hN).impE orbit

/-- The supply guard suffices for the rounded coset source and for independence
of the matrix that is actually stored in the trace packets. -/
theorem GaussianWitness.coset_lift_ranks (u : GaussianWitness) (q : Request)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let w := (u.cosetProjection q).orbit
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] liftRanks q w ⋏
      fullColumns (w.selectedBasis s t I) w.maps.target (w.selectedRank s t I) := by
  intro w s t I
  have orbit := u.coset_orbit_data q hN
  exact .andI (lift_ranks_of_orbit q w hN orbit) ((u.cosetProjection q).selected_full s t I orbit)

#print axioms ranks_at_orbit
#print axioms lift_ranks_of_orbit
#print axioms GaussianWitness.coset_lift_ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
