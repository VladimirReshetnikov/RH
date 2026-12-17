import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMomentClocks
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeBudget

/-! # The ordinary cutoff budget covers every matrix residue code

Use the two actual level primes and the full number of places.
Even the count of all matrices, without imposing invertibility,
fits after charging the factor b^40. One copy of b^(k³ f) suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.MatrixCodeBudget (matrix_codes)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)

theorem cutoff_budget_of_supply (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let f := fullCount (num 18480) x
    let b := cofinalBase s x j
    let M := progressionModulus s.leftModulus s.twist x
    let width := windowWidth s x j
    let q := first s.twist M b width
    let p := second s.twist M b width
    let ρ := rank (nearRank x)
    let k := sourceRank x
    let d := k+(two*ρ+one)
    [r.supplyGuard t] ⊢[PRAAx] le (pw b (num 40)*pw (q*p) (d*d*f)) (pw b (pw k (num 3)*f)) := by
  intro s x j f b M width q p ρ k d
  have clocks := moment_clocks_of_supply r t hN one one one one one one
  have par := clocks.andE₂.andE₁
  have cap : [r.supplyGuard t] ⊢[PRAAx] le (num 32000*pw (succ ρ) (num 9)) k :=
    clocks.andE₂.andE₂.andE₁
  have low : [r.supplyGuard t] ⊢[PRAAx] le (num 32000*succ ρ) k :=
    le_trans (mul_le_mul_left _ (le_base_pw (Common.one_le_succ (num 8)))) cap
  have hk : [r.supplyGuard t] ⊢[PRAAx] le (num 132) k := by ipra_le! with [low]
  have hd : [r.supplyGuard t] ⊢[PRAAx] le d (two*k) := by
    unfold d
    ipra_le! with [low]
  have hf : [r.supplyGuard t] ⊢[PRAAx] le one f := by
    unfold f
    rw [← query_modulus r]
    exact par.andE₂.andE₂.andE₁
  exact matrix_codes (le_trans Common.one_le_two par.andE₁) hf
    (le_trans (by ipra_le!) hk) hd par.andE₂.andE₂.andE₂.andE₂.andE₁
    (le_trans (by ipra_le!) hk)

#print axioms cutoff_budget_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
