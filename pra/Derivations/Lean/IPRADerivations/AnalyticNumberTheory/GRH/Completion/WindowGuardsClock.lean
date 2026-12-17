import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogNode
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DyadicBounds

/-!
# The log and kernel clock guards from one linear lower bound on each clock

Notation as in `WindowLogNode`: at the base datum `x` the base grid `g₀` has the shift `u/v'`
(`u = u₀`, `v' = v₀`), the kernel clock `q` and the log clock `P = p ∸ v`. The guards
`logClockGuard g₀ U S x` and `kernelGuard g₀ U K S x` are, with `V = U + 1`, `a = K V`,
`B = 1 + 3^V V`, `B' = 1 + 3^a a`:

  `3^V · 7u · 2^(S+4) ≤ 2^P v'`;
  `3^V · 7u · 2^(S+4) ≤ 2^q v'`, `S + 4 ≤ q`, `8(B'+1) ≤ 2^q`, `2(B+1) · 2^(S+2) · 2B' ≤ 2^q`.

All left sides are nondecreasing in `U` and `S`. The clock guards use the following dyadic bounds.

* From `DyadicBounds`, `three_pow_le`, `le_unit_self`, `three_pow_mul_le`, `seven_le`: `3^a ≤ 2^(2a)`, `a ≤ 2^a`,
  `3^a a ≤ 2^(3a)`, `7u ≤ 2^(u+3)`;
* `log_clock_guard`: for `U ≤ Ū`, `S ≤ S̄`, `1 ≤ v'` and

    `2(Ū+1) + u + S̄ + 7 ≤ P`,

  the log clock guard `logClockGuard g₀ U S x`;
* `kernel_clock_guard`: for `U ≤ Ū`, `S ≤ S̄`, `1 ≤ v'` and

    `3(K+1)(Ū+1) + u + S̄ + 7 ≤ q`,

  the kernel guard `kernelGuard g₀ U K S x`. (The four parts need `q ≥ 2V + u + S + 7`,
  `q ≥ S + 4`, `q ≥ 3a + 5` and `q ≥ 3V + 3a + S + 7`.)

So each clock guard is one linear lower bound on the clock, in the bounds `Ū`, `S̄` of the radius and
the precision. Not proved here: the hypotheses of `log_clock_guard`, `kernel_clock_guard` (they are
discharged on the schedule in `WindowGuardsPole`, except the linear lower bounds on the clocks).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open WindowLogNode (logClockGuard kernelGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export DyadicBounds (unit_congr unit_add unit_mono unit_le_mul unit_five three_pow_le
  le_unit_self three_pow_mul_le seven_le base_le)

/-! ### The log clock guard -/

/-- The log clock guard from `U ≤ Ub`, `S ≤ Sb`, `1 ≤ v'` and `2(Ub+1) + u + Sb + 7 ≤ p ∸ v`. -/
theorem log_clock_guard (g₀ : Grid) (U S x Ub Sb : PTm n)
    (hU : Γ ⊢[PRAAx] le U Ub) (hS : Γ ⊢[PRAAx] le S Sb)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x))
    (hL : Γ ⊢[PRAAx] le (two*(Ub+one)+scalarAt g₀.shiftNumerator x+Sb+num 7)
      (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))) :
    Γ ⊢[PRAAx] logClockGuard g₀ U S x := by
  unfold logClockGuard
  exact le_trans (base_le (U+one) _ S) (le_trans (unit_mono (by ipra_le! with [hL, hU, hS])) (unit_le_mul _ hv))

/-! ### The kernel clock guard -/

/-- The kernel guard from `U ≤ Ub`, `S ≤ Sb`, `1 ≤ v'` and `3(K+1)(Ub+1) + u + Sb + 7 ≤ q`. -/
theorem kernel_clock_guard (g₀ : Grid) (U K S x Ub Sb : PTm n)
    (hU : Γ ⊢[PRAAx] le U Ub) (hS : Γ ⊢[PRAAx] le S Sb)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x))
    (hq : Γ ⊢[PRAAx] le (num 3*(K+one)*(Ub+one)+scalarAt g₀.shiftNumerator x+Sb+num 7)
      (scalarAt g₀.kernelClock x)) :
    Γ ⊢[PRAAx] kernelGuard g₀ U K S x := by
  unfold kernelGuard
  -- `3^V · 7u · 2^(S+4) ≤ 2^q v'`
  have g1 := le_trans (base_le (Γ := Γ) (U+one) (scalarAt g₀.shiftNumerator x) S)
    (le_trans (unit_mono (by ipra_le! with [hq, hU, hS] : Γ ⊢[PRAAx] le _ (scalarAt g₀.kernelClock x)))
      (unit_le_mul _ hv))
  -- `S + 4 ≤ q`
  have g2 : Γ ⊢[PRAAx] le (succ (succ (succ (succ S)))) (scalarAt g₀.kernelClock x) := by ipra_le! with [hq, hS]
  -- `8(B'+1) ≤ 2^q`
  have hB := three_pow_mul_le (Γ := Γ) (K*(U+one))
  have hX := unit_positive (Γ := Γ) (num 3*(K*(U+one)))
  have hW3 : Γ ⊢[PRAAx] le (unit (num 3*(K*(U+one)))*num 32) (unit (scalarAt g₀.kernelClock x)) :=
    le_congr ((unit_add _ _).eqTrans (congrMul (.eqRefl _) unit_five)) (.eqRefl _)
      (unit_mono (by ipra_le! with [hq, hU]))
  have g3 : Γ ⊢[PRAAx] le (num 8*(one+pw (num 3) (K*(U+one))*(K*(U+one))+one)) (unit (scalarAt g₀.kernelClock x)) := by
    ipra_le! with [hW3, hB, hX]
  -- `2(B+1) · 2^(S+2) · 2B' ≤ 2^q`
  have hW4 : Γ ⊢[PRAAx] le (unit (num 3*(U+one))*unit (num 3*(K*(U+one)))*unit (succ (succ S))*num 32)
      (unit (scalarAt g₀.kernelClock x)) :=
    le_congr ((unit_add _ _).eqTrans (congrMul ((unit_add _ _).eqTrans (congrMul (unit_add _ _) (.eqRefl _))) unit_five))
      (.eqRefl _) (unit_mono (by ipra_le! with [hq, hU, hS]))
  have hAB := Common.mul_le_mul
    (by ipra_le! with [three_pow_mul_le (Γ := Γ) (U+one), unit_positive (Γ := Γ) (num 3*(U+one))] :
      Γ ⊢[PRAAx] le (one+pw (num 3) (U+one)*(U+one)+one) (num 3*unit (num 3*(U+one))))
    (by ipra_le! with [hB, hX] :
      Γ ⊢[PRAAx] le (one+pw (num 3) (K*(U+one))*(K*(U+one))) (two*unit (num 3*(K*(U+one)))))
  have g4 : Γ ⊢[PRAAx] le (two*(one+pw (num 3) (U+one)*(U+one)+one)*
      (unit (succ (succ S))*(two*(one+pw (num 3) (K*(U+one))*(K*(U+one)))))) (unit (scalarAt g₀.kernelClock x)) := by
    ipra_le! with [hW4, hAB]
  exact .andI g1 (.andI g2 (.andI g3 g4))

#print axioms log_clock_guard
#print axioms kernel_clock_guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowGuardsClock
