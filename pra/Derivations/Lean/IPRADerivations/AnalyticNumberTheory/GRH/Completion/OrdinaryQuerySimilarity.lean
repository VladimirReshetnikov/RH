import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceImaginaryNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceLevel

/-! # The similarity of the ordinary trace lattice at the selected level

The interval search already supplies the two coordinates of the
level prime. Use the imaginary unit of the same order as the scans.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalCoupled (gaussian gaussian_similarity traceSimilarity)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryTraceOrder (levelTables levelUnit level_order_at)
open PrincipalLevelSplitRoot (betaReal betaImag)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPrime (final_level_of_interval)

theorem field_squares (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let N := fieldPrime r.movingInputs (movingOrder t)
    [r.supplyGuard t] ⊢[PRAAx] betaReal N*betaReal N + betaImag N*betaImag N ≐ N := by
  intro N
  let s := r.movingInputs
  have guards := (selected_query r hN).wk (ψ := r.supplyGuard t)
  have src := guards.andE₁
  have avail := (prime_of_supply r t one hN).andE₂.andE₁
  exact (final_level_of_interval s.leftModulus s.twist cutoffCoordinate _ _ src.andE₁
    (le_trans Common.one_le_two src.andE₂.andE₁.andE₁) guards.andE₂.andE₁ avail).andE₂

def levelSimilarity (x N f : PTm 1) :=
  gaussian (levelTables x).E (levelUnit x) (betaReal N) (betaImag N) (two*f)

theorem field_similarity (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    {f : PTm 1} (count : [r.supplyGuard t] ⊢[PRAAx] f ≐ fullCount (num 18480) cutoffCoordinate) :
    let N := fieldPrime r.movingInputs (movingOrder t)
    let A := levelTables cutoffCoordinate
    [r.supplyGuard t] ⊢[PRAAx] traceSimilarity A.E A.a A.C
      (levelSimilarity cutoffCoordinate N f) N (two*f) := by
  have ord := level_order_at cutoffCoordinate count
  exact gaussian_similarity ord.andE₂.andE₁.andE₂.andE₁ ord.andE₂.andE₂ (field_squares r t hN)

#print axioms field_squares
#print axioms field_similarity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
