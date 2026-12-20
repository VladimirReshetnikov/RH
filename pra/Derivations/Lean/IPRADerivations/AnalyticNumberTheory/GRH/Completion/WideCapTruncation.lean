import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapCoefficients

/-!
# Truncation from a wide germ cap

The coefficient tables in `WideCapCoefficients` imply the two bounds used in
`ChartRecentringTail.tail_bound`. The guard then pays for the factor `(d+1)^2 (B+1)`
and converts the tail bound to the target precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalMetric (bounded)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (coefficientRows)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open WideCapCoefficients (low_caps high_caps disk_circle)

export ChartRecentringTail
  (recentredTerm subst_recentredTerm recentredData subst_recentredData recentredBody recentred
    subst_recentred recentred_body_at recentred_bound tailData subst_tailData tailTerm subst_tailTerm
    tailBody tailValue subst_tailValue tail_body_at tail_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export ChartWeights (binom_term chartNumerator subst_chartNumerator numerator_cap offset_range)

/-- Part 1 of the overlap: the tail `T_h` of the recentred short window is at most `2^-s` on the
unit disk of the chart coordinate, from the germ cap on `|z| ≤ 32`, the coefficient table of the
longer window `N` at precision `p`, the order relations `I ≤ d`, `8I ≤ p`, `4d ≤ p`, `5h ≤ I+1`
and the guard `(d+1)^2 (B+1) 2^s ≤ 2^(7h)`. -/
theorem truncation_bound (weight argument : PTm 2) (M N d I h y C B p s v : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] diskCap C (num 32) one B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (hI : Γ ⊢[PRAAx] le I d) (h8 : Γ ⊢[PRAAx] le (num 8*I) p) (h4 : Γ ⊢[PRAAx] le (num 4*d) p)
    (h5 : Γ ⊢[PRAAx] le (num 5*h) (succ I))
    (guard : Γ ⊢[PRAAx] le (succ d*(succ d*(B+one))*unit s) (unit (num 7*h)))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (tailValue weight argument M d h y v) one (unit s) := by
  have circle := disk_circle C (num 32) B wide
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos) (by ipra_le! with [guard])
    (tail_bound weight argument M d I y B h v
      (low_caps weight argument M N d I y C B p hMN hw ha hC hcan circle obs hI h8)
      (high_caps weight argument M N d y C B p hMN hw ha hC hcan circle obs h4) h5 hv)

#print axioms truncation_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapTruncation
