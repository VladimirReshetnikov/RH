import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrincipalEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCofinalCharges
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexUniform

/-! # Index allowances at the selected field prime

The ordinary supply guard gives the lower bound on the field prime
needed for the index estimate. Both the requested width and the
width paid by the principal data can be the same term. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open TerminalGainPrice (at_variable)
open TerminalIndexEffective (ready request funded)
open TerminalIndexTable (row)

theorem index_ready_of_supply (q : Request) (m h : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] ready (principalData q q.tailOrder (succ m)) h h (var 0) := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  have src := q.supply_sources q.tailOrder
  have far := (prime_of_supply q q.tailOrder (succ m) hN).andE₂.andE₂.andE₂.andE₁
  simp only [ready,at_variable]
  exact TerminalCofinalCharges.of_guards s cutoffCoordinate t (succ m) (fieldPrime s t) h h
    src.andE₁ src.andE₂ (q.supply_large q.tailOrder) (Common.one_le_succ m) far (by ipra_le!)

theorem index_funded_of_supply (q : Request) (m P τ h p : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let z := principalData q q.tailOrder (succ m)
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] prime p ⟶
      le (P*request z one τ h p (var 0)) (row z P (τ*h) p (var 0)) := by
  intro z
  have ok := index_ready_of_supply q m h hN
  ipra_enter [hp] with [ok]
  have cap := funded z P τ h h p (var 0) hp ok
  simpa only [at_variable] using
    le_congr (TerminalIndexSplit.request_scale z P τ h p (var 0)).eqSymm (.eqRefl _) cap

#print axioms index_ready_of_supply
#print axioms index_funded_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
