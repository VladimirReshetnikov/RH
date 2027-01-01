import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbitBits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrbitWidth
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTargetDimension

/-! # The marked target accommodates the translated orbit

The binary tests give at least as many coordinates as the realified
group has rows. The bound is uniform in the grid parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank admissible_rank_bounds)
open TerminalLiftBranchCost (target_dimension)

variable {M : PRAModel} {z : M.V}

theorem orbit_le_target (m : PTm 1) (gen : Generated M z)
    (guard : rankRequest.supplyGuard rankRequest.tailOrder ∈ theory M z) :
    le (translatedOrbit rankRequest m).frame.trace.columns (targetCount rankRequest) ∈ theory M z := by
  let q := rankRequest
  let S := q.movingInputs
  let x := cutoffCoordinate
  let t := q.tailOrder
  let Δ := [q.supplyGuard t]
  have get : ∀ {φ : Fm PTm 1}, (Δ ⊢[PRAAx] φ) → φ ∈ theory M z :=
    fun {_} h => of_derivation (ipra_uses [guard]) h
  have hx := (trace_query_size q t).andE₁
  have pos := le_trans (Common.one_le_succ (num 62500)) hx
  have sq := (admissible_rank_bounds x pos).andE₁
  have hm : Δ ⊢[PRAAx] le (num 4) (nearRank x) :=
    Common.le_of_sq_le (le_trans (show Δ ⊢[PRAAx] le (num 4*num 4) (num 62501) by ipra_le!)
      (le_trans hx sq))
  have src := q.supply_sources t
  have dim := target_dimension S x (movingOrder t) gen (get src.andE₁) (get src.andE₂)
    (get (q.supply_large t)) (get hm)
  rw [show S.leftModulus = num 18480 from query_modulus q] at dim
  ipra_derive [bound := get (le_trans (rank_orbit_width m) PrincipalSlots.orbit_bits),dim]
  exact le_trans bound dim

#print axioms orbit_le_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
