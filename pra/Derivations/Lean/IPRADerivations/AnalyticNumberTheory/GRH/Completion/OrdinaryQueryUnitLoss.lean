import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitClassTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexLossTail
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeReading
import IPRADerivations.Core.OffsetOrder

/-! # Isolating the exceptional prime in the loss for the rational unit

At a prime at or beyond the far cutoff, the only possible loss is
the exceptional row. Its full clearing factor comes out of the sum.
The remaining ordinary loss uses the same prefix as the class-one sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 44500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_of_prime)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderHarmonicBound (logNum)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (beyond_cutoff level_at small_zero_at_cutoff)

variable {Γ : List (Fm PTm 1)} (z : SourceData)

def unitLevelCredit (M L : PTm 1) :=
  num 4*z.lifts*z.placeCount*z.base*logNum M (fact L) z.exceptionPrime

theorem loss_before_level {n : ℕ} {Δ : List (Fm PTm n)} (w : PTm 2) (y : PTm n)
    (high : Δ ⊢[PRAAx] le (scalarAt z.far y) (scalarAt z.exceptionPrime y)) :
    Δ ⊢[PRAAx] ap2 (sumF (z.signed.neg*w)) (scalarAt z.exceptionPrime y) y ≐
      ap2 (sumF (z.signed.neg*w)) (scalarAt z.far y) y := by
  ipra_sum_cut from high [hi] with [high] using [subst_scalarAt]
  rw [inst2_mul,z.loss_at]
  have below := lt_congr (.eqRefl _) (eq_add_of_le high).eqSymm
    (Order.add_lt_add_left _ hi)
  exact mul_eq_zero_of_left (beyond_cutoff _ _ _ _ _ _ _ _ _ _
    (le_add_right _ _) (Common.ne_of_lt below))

theorem unit_loss_split (M L N : PTm 1)
    (hp : Γ ⊢[PRAAx] prime z.exceptionPrime)
    (high : Γ ⊢[PRAAx] le z.far z.exceptionPrime)
    (inside : Γ ⊢[PRAAx] lt z.exceptionPrime N) :
    let w := column M L
    Γ ⊢[PRAAx] unitLoss z w N ≐ unitLoss z w z.far +
      fact z.far*(z.baseLogDen*z.baseLogDen)*unitLevelCredit z M L := by
  intro w
  have far : Γ ⊢[PRAAx] le (scalarAt z.far (var 0)) (scalarAt z.exceptionPrime (var 0)) := by
    simpa only [at_variable] using high
  have tail := TerminalIndexLossTail.trim z w N (var 0) far (by rw [at_variable]; exact inside)
  have cut := loss_before_level z w (var 0) far
  simp only [at_variable] at tail cut
  refine tail.eqTrans ((sum_succ' _ _ _).eqTrans (congrAdd cut ?_))
  have hit := level_at z.twist z.far z.exceptionPrime z.lifts z.placeCount (z.near*z.base)
    z.base z.baseLogNum z.baseLogDen (small_zero_at_cutoff _ _ _ high)
  have read : Γ ⊢[PRAAx] inst2 w z.exceptionPrime (var 0) ≐ logNum M (fact L) z.exceptionPrime := by
    simp only [w,column,inst2,TerminalGainWeight.subst_log,subst_scalarAt,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one,at_variable]
    unfold TerminalGainWeight.log
    exact (congrMul (isP_of_prime hp) (.eqRefl _)).eqTrans (one_mul _)
  rw [inst2_mul,z.loss_at]
  simp only [at_variable]
  refine (congrMul hit read).eqTrans ?_
  unfold TerminalOriginalPrimeLoss.level TerminalOriginalPrimeLoss.denominator unitLevelCredit
  ipra_ring

theorem unit_loss_level (q : Request) (B M L : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := principalData q q.tailOrder B
    Γ ⊢[PRAAx] le (fact s.far*(s.baseLogDen*s.baseLogDen)*unitLevelCredit s M L)
      (unitLoss s (column M L) (unitRange q B)) := by
  intro s
  have cert := ((prime_of_supply q q.tailOrder B hN).impI.ofNil.impE guard).andE₂.andE₂
  have hp : Γ ⊢[PRAAx] prime s.exceptionPrime := prime_of_test cert.andE₁
  have inside : Γ ⊢[PRAAx] lt s.exceptionPrime (unitRange q B) := le_add_right _ _
  have eq := unit_loss_split s M L (unitRange q B) hp cert.andE₂.andE₁ inside
  exact le_congr (.eqRefl _) eq.eqSymm (le_add_left _ _)

#print axioms loss_before_level
#print axioms unit_loss_split
#print axioms unit_loss_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
