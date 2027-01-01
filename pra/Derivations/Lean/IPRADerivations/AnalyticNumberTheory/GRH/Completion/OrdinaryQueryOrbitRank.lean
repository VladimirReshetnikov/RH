import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInitialRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbitDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolSchedule

/-! # Rank of the reference matrix at the requested orbit width

Use the selected rank and trace data of the plan itself. The diagram
provides both a retained row and enough independent marked coordinates
for all requested columns. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianFillingAction (seedIndex_spec)
open GaussianFillingExtension (fits_diagram)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianTranslatedNonconstant (recode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open TerminalLiftBranchCost (target_valid last_room lowerProgram)

variable {M : PRAModel} {z : M.V}

theorem dominatesAt.rank_supply (hx : dominatesAt M z (var 0)) :
    rankRequest.supplyGuard rankRequest.tailOrder ∈ theory M z := by
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  exact dom.ordinary_supply cutoff

namespace TranslatedTable

theorem PoolPlan.rows_positive {Γ : List (Fm PTm 1)} (a : PoolPlan) (q : Request) (b : PTm 1) :
    Γ ⊢[PRAAx] le one (a.rows q b).rows := by
  let S := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  exact le_trans (Common.one_le_succ _) (seedIndex_spec (target_valid S x t)
    (fits_diagram lowerProgram _ _ _ (Common.le_pred_of_lt (last_room S x t)))).andE₁

theorem PoolPlan.rank_fits (a : PoolPlan) (b : PTm 1) (hx : dominatesAt M z (var 0)) :
    le (a.rank rankRequest b) (a.rows rankRequest b).columns ∈ theory M z :=
  of_derivation (ipra_uses [hx.rank_supply])
    (framed_lift_ranks rankRequest a.grid a.powerIndex a.degreeIndex zero (a.profile rankRequest b)
      (le_add_left _ _)).andE₁.andE₂.andE₂.andE₂.andE₁

namespace ColumnChoices

theorem rank_on_orbit (u : ColumnChoices) (p : PoolPlan) (b X m F J μ i : PTm 1) (y : PoolSide)
    {h a : PTm 1} (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (hi : lt i (succ p.degreeIndex) ∈ theory M z)
    (hh : lt h (rowCount b (var 0)) ∈ theory M z) (ha : lt a (liftCount b (var 0)) ∈ theory M z)
    (nz : neg (recode (projectionEntry b h a) ≐ qzero) ∈ theory M z) :
    let q := rankRequest
    let d := p.rows q b
    let R := d.rows*d.classes
    let r := p.rank q b
    let T := u.pivotReference q b X (candidates q b d.rows) R m r F J μ i d y
    (rank X R m ≐ r) ∈ theory M z →
    primaryReadings q b X m r T d M z →
    (rank T R d.columns ≐ d.columns) ∈ theory M z := by
  intro q d R r T
  have dims : targetShape q b d := ⟨rfl,rfl,rfl,rfl⟩
  exact u.rank_from_marked q b X m r F J μ i d y gen hx cover dims
    (of_derivation .nil (p.rows_positive q b)) hi (orbit_le_target p.grid gen hx.rank_supply) hh ha nz

#print axioms dominatesAt.rank_supply
#print axioms PoolPlan.rows_positive
#print axioms PoolPlan.rank_fits
#print axioms rank_on_orbit

end ColumnChoices
end TranslatedTable
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
