import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseOrders
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftRanks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryShortProduct

/-! # Rank of the phase selection

The same phase table that bounds the determinant supplies the orbit
hypotheses for greedy selection. The rank estimate applies to the
measured columns used by the local prime comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalFullRankSolver (fullColumns)

variable (u : GaussianWitness) (q : Request)

theorem phase_lift_ranks
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let w := u.phaseOrbit q
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] liftRanks q w ⋏
      fullColumns (w.selectedW s t I) w.maps.rows (w.selectedRank s t I) := by
  intro w s t I
  let a := u.denominatorProjection q (u.phaseTable q) (u.gridDivisor q)
  have orbit := u.orbit_of_denominator q _ _ hN (u.phase_table_tests q hN)
  exact .andI (lift_ranks_of_orbit q w hN orbit) (a.measured_full s t I orbit)

theorem phase_ranks {D : PRAModel} {x : D.V} (e : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory D x) (he : le one e ∈ theory D x) :
    let w := u.phaseOrbit q
    let s := q.movingInputs
    let r := w.selectedRank s (movingOrder q.tailOrder) (fieldDiscriminant s)
    comparisonRanks q r w.frame.trace.columns e w.M (theory D x) := by
  intro w s r
  have ranks := of_derivation (ipra_uses [guard]) (u.phase_lift_ranks q hN).andE₁
  simp only [liftRanks, mem_and_iff] at ranks
  exact ⟨ranks.2.2.1,ranks.2.2.2.1,ranks.2.2.2.2.1,he,ranks.1⟩

#print axioms phase_lift_ranks
#print axioms phase_ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
