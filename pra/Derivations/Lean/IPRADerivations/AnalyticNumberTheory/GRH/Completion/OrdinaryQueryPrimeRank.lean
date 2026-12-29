import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalLevelPrimeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFlatSize
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimeRank

/-! # A prime-rank alternative at the ordinary level primes

The progression and the computed norm pair are the original ones.
For each exceptional prime, one of the two bases separates every
powered orbit at the alternative rank. This does not change the rank
in the existing determinant construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalRateHeckeBudget (level_product_bits)
open SelectedLevelFinalPrime (sixteen_of_orig)
open BertrandRank (primeRank)
open Primes (prime)
open ModularArithmetic.GeometricResidues (suitable)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable {Γ : List (Fm PTm 1)} (q : Request) (t : PTm 1)

theorem query_base_bits (guard : Γ ⊢[PRAAx] q.supplyGuard t) :
    Γ ⊢[PRAAx] le (cofinalBase q.movingInputs cutoffCoordinate (movingOrder t)) (pw two cutoffCoordinate) := by
  let B := cofinalBase q.movingInputs cutoffCoordinate (movingOrder t)
  have src := (Prf.impI (q.supply_sources t)).ofNil.impE guard
  have large := (Prf.impI (q.supply_large t)).ofNil.impE guard
  have up : Γ ⊢[PRAAx] le B (pw B (num 11)) := le_base_pw (Common.one_le_succ _)
  have h := level_product_bits _ _ _ B B src.andE₁ src.andE₂ large up up
  exact le_trans (le_congr (.eqRefl _) (Common.pw_two B) (le_base_pw Common.one_le_two)) h

theorem query_prime_rank (ℓ : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard t)
    (he : Γ ⊢[PRAAx] prime ℓ) :
    let x := cutoffCoordinate
    let a := firstLevelPrime q.movingInputs x (movingOrder t)
    let b := secondLevelPrime q.movingInputs x (movingOrder t)
    Γ ⊢[PRAAx] (prime a ⋏ prime b) ⋏
      (suitable a (primeRank x) ℓ ⋎ suitable b (primeRank x) ℓ) := by
  let s := q.movingInputs
  have src := (Prf.impI (q.supply_sources t)).ofNil.impE guard
  have pair := level_primes s cutoffCoordinate (movingOrder t) (query_modulus q) src
    guard.andE₂.andE₂ guard.andE₂.andE₁
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [show s.leftModulus = num 18480 from query_modulus q]
    exact dvd_self' (Common.succ_pos (num 18479))
  have h := ((Prf.impI (trace_query_size q t)).ofNil.impE guard).andE₁
  have hx : Γ ⊢[PRAAx] le (num 66) cutoffCoordinate :=
    le_trans (le_of_eq_add (d := num 62435) (by ipra_ring)) h
  exact .andI pair.andE₁ (PrincipalLevelPrimeRank.choose _ _ _ _ _ ℓ hx
    (query_base_bits q t guard) (sixteen_of_orig _ orig) he.andE₁ pair.andE₂.andE₂)

#print axioms query_base_bits
#print axioms query_prime_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
