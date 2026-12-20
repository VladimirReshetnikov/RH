import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.PrimePowerCutoffTableReading
import IPRADerivations.AnalyticNumberTheory.Primes.Progressions.OneSidedDyadicTransfer
import IPRADerivations.Foundations.StandardModel.StandardClosedOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale

/-!
# Raw inequalities for the computed cutoff comparator

Read the literal comparator, pay the binary floors, and retain
the two raw-product directions at the original cutoffs. At numeral
inputs a supplied standard-model family of character estimates
gives closed proofs for the actual compiled comparator terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffEndpoint

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open PrimePowerComparator (comparatorProduct)
open PrimePowerCutoffTable (cutoffTable retainedCount)
open PrimePowerCutoffTableReading (read_cutoff_comparator)
open OneSidedCharacterTransfer (comparator comparator_positive HasCharacterBounds)
open OneSidedDyadicTransfer (dyadicDifference comparator_dyadic_bound raw_of_floors)
open OneSidedReportScale (reportL)
open StandardArithmetic (eval_mul eval_pw eval_two)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Foundations.StandardClosedOrder (prove_closed_le)

variable {n : ℕ}

/-- The exact divisor comparator at the computed cutoff. -/
def compiledComparator (m y : PTm n) : PTm n := comparatorProduct (cutoffTable y) m (retainedCount y)

/-- An integer budget for the comparator's dyadic difference before the
two extra units needed by the raw products. -/
def dyadicBudget (m n : ℕ) : ℕ := 45501*m*(Nat.sqrt n+1)*(reportL n)^2

private theorem floor_bound (m n : ℕ) (hm : 0 < m) (hn : 100 ≤ n)
    (h : HasCharacterBounds m n 6500 (reportL n : ℝ)) :
    |(dyadicDifference (comparator m (2*n)) (comparator m n) : ℝ)| ≤ dyadicBudget m n := by
  have hL : (1 : ℝ) ≤ reportL n := by exact_mod_cast Nat.succ_pos (Nat.log 2 (2*n))
  have sq := Real.real_sqrt_le_nat_sqrt_succ (a := n)
  refine (comparator_dyadic_bound m n (reportL n) hm hn hL h).trans ?_
  unfold dyadicBudget
  push_cast
  gcongr

/-- The raw numerical comparator inequalities, with the exact cost used for
the two closed object instances. -/
theorem comparator_raw_bounds (m n : ℕ) (hm : 0 < m) (hn : 100 ≤ n)
    (h : HasCharacterBounds m n 6500 (reportL n : ℝ)) :
    let X := comparator m (2*n)
    let Y := comparator m n
    let B := dyadicBudget m n+2
    2*X ≤ Y^2*2^B ∧ Y^2 ≤ X*2^B :=
  raw_of_floors _ _ _ (comparator_positive m (2*n)) (comparator_positive m n)
    (floor_bound m n hm hn h)

/-- At every fixed pair of report cutoffs, the supplied character bounds
give both closed iPRA raw inequalities for the actual gcd comparator. -/
theorem prove_comparator_raw_at_numerals (m n₀ : ℕ) (hm : 0 < m) (hn : 100 ≤ n₀)
    (h : HasCharacterBounds m n₀ 6500 (reportL n₀ : ℝ)) :
    let X : PTm 0 := compiledComparator (num m) (num (2*n₀))
    let Y : PTm 0 := compiledComparator (num m) (num n₀)
    let B : PTm 0 := num (dyadicBudget m n₀+2)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] le (two*X) (pw Y two*pw two B) ⋏ le (pw Y two) (X*pw two B) := by
  intro X Y B
  have hX : termValue X Fin.elim0 = comparator m (2*n₀) := by
    simpa only [X, compiledComparator, eval_numeral] using read_cutoff_comparator (num m) (num (2*n₀)) Fin.elim0
  have hY : termValue Y Fin.elim0 = comparator m n₀ := by
    simpa only [Y, compiledComparator, eval_numeral] using read_cutoff_comparator (num m) (num n₀) Fin.elim0
  have bounds := comparator_raw_bounds m n₀ hm hn h
  refine .andI (prove_closed_le _ _ ?_) (prove_closed_le _ _ ?_)
  · simpa only [B, eval_mul, eval_pw, eval_two, hX, hY, eval_numeral] using bounds.1
  · simpa only [B, eval_mul, eval_pw, eval_two, hX, hY, eval_numeral] using bounds.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffEndpoint
