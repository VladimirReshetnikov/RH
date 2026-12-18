import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIntegralBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridBasis

/-! # Install the repeated grid at an ordinary query

The width of the rounded coset prefix is unchanged. The permutation
identifying one coset with the phase grid suffices for the entire
basis, with the denominator already priced at this query. -/

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis.RetainedBlocks (groups_spec)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (upper)
open SpreadLinkChosenPrime (rank)
open SpreadSplit.Bessel (gridPermutation gridCosetBasis grid_coset_basis)

variable (u : GaussianWitness) (r : Request) {P Q : PTm 2} {z : PTm 1}

def gridTable (P : PTm 2) (z : PTm 1) :=
  let e := querySpan r u.data.projection.span
  let g := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  let R := pw e.q (pred (upper g k*e.f)) * pw e.p (pred (upper g k*e.f))
  gridCosetBasis P e.q e.p g k e.f (u.selectedGroups r) R z

theorem grid_table_tests (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (hg : let e := querySpan r u.data.projection.span
          let g := rank (nearRank cutoffCoordinate)
          let k := sourceRank cutoffCoordinate
          let R := pw e.q (pred (upper g k*e.f)) * pw e.p (pred (upper g k*e.f))
          [r.supplyGuard r.tailOrder] ⊢[PRAAx] gridPermutation P Q e.q e.p g k e.f R z) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.denominatorTests r (u.gridTable r P z) (u.gridDivisor r) := by
  have fields := bessel_fields r u.data false hN
  have pos : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (sourcePeriod r r.tailOrder) :=
    pw_one_le (Common.one_le_succ _) _
  have fit := (groups_spec pos (show [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (num 4) by ipra_le!)
    (query_coset_room r u.data hN)).andE₂.andE₁
  have a := grid_coset_basis fields.andE₁ fields.andE₂.andE₁ (width_of_supply r r.tailOrder)
    (middle_positive r r.tailOrder) (query_place_positive r hN) fit
    (Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two fields.andE₁.andE₁) _)
      (pw_one_le (le_trans Common.one_le_two fields.andE₂.andE₁.andE₁) _)) hg
  exact u.denominator_of_basis r _ _ a.andE₁ a.andE₂

#print axioms grid_table_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
