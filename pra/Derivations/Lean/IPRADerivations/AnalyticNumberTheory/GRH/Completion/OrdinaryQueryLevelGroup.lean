import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPrimes
import IPRADerivations.Foundations.DyadicSize

/-! # A level factor for the class projection

The two residue groups are counted by the empty row at precision
zero. Their product with the trace index fits the class bound.
The same multiplication estimate leaves a separate factor for the
positive twists. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total_pos)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime level_primes)
open TerminalRateHeckeBudget (classBound classOrder flat_fits)

variable (q : Request) (t : PTm 1)

def levelGroup :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let j := movingOrder t
  classOrder (firstLevelPrime s x j) (secondLevelPrime s x j) (auxiliaryRank x)
    (fullCount s.leftModulus x)

theorem level_group_bits :
    [q.supplyGuard t] ⊢[PRAAx] le one (levelGroup q t) ⋏
      le (levelGroup q t) (pw two (pw cutoffCoordinate (num 34))) := by
  let s := q.movingInputs
  let x := cutoffCoordinate
  let j := movingOrder t
  let a := firstLevelPrime s x j
  let b := secondLevelPrime s x j
  have src := q.supply_sources t
  have h := level_primes s x j (query_modulus q) src Prf.hyp0.andE₂.andE₂ Prf.hyp0.andE₂.andE₁
  have ha := h.andE₁.andE₁.andE₁
  have hb := h.andE₁.andE₂.andE₁
  have cap := flat_fits s x j a b zero src.andE₁ src.andE₂ (q.supply_large t) ha hb
    h.andE₂.andE₁.andE₁.andE₂ h.andE₂.andE₁.andE₂.andE₂ (zero_le _)
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two ha) (le_trans Common.one_le_two hb)
  have grow := mul_le_mul_left (levelGroup q t)
    (pw_one_le pos (num 8*fullCount s.leftModulus x*zero))
  exact .andI (total_pos _ _ ha hb)
    (le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) grow) cap.andE₂)

theorem trace_product_fits {Γ : List (Fm PTm 1)}
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard t) {b U : PTm 1}
    (lo : Γ ⊢[PRAAx] le (num 29) b)
    (hi : Γ ⊢[PRAAx] le b (num 2000))
    (h : Γ ⊢[PRAAx] le one U ⋏ le U (pw two (pw cutoffCoordinate b))) :
    Γ ⊢[PRAAx] classBound (traceIndex q*U) cutoffCoordinate := by
  have hx := ((Prf.impI (trace_query_size q t)).ofNil.impE guard).andE₁
  have h₂ : Γ ⊢[PRAAx] le two cutoffCoordinate := le_trans (by ipra_le!) hx
  have H := (Prf.impI (trace_index_bits q t hN)).ofNil.impE guard
  have bound := LeanProofs.IPRA.Foundations.DyadicSize.mul_bound h₂ lo H.andE₂ h.andE₂
  have up := pw_le_pw_exp (le_trans Common.one_le_two h₂) (Common.succ_le_succ hi)
  exact .andI (Common.one_le_mul _ _ H.andE₁ h.andE₁)
    (le_trans bound (pw_le_pw_exp Common.one_le_two up))

theorem trace_level_fits (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard t] ⊢[PRAAx] classBound (traceIndex q*levelGroup q t) cutoffCoordinate :=
  trace_product_fits q t hN Prf.hyp0 (b := num 34) (by ipra_le 5) (by ipra_le 1966) (level_group_bits q t)

#print axioms level_group_bits
#print axioms trace_product_fits
#print axioms trace_level_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
