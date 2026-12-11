import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.DyadicCharacterReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistCharacterPowerBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarefreeWindowBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiMeanZero

/-!
# Bounds for the reflected Jacobi sum in the twist moment

The two natural sign sums read `χ_m(-v)` for `1 ≤ v ≤ N`.
For every modulus each part of each summand is at most one. At an odd
squarefree modulus greater than one, the exact window-energy bound
gives the exponent-cleared estimate for the same reflected sum.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReflectedJacobiBound

open_ipra
open AbsDiff (absd absd_le)
open DyadicCharacterReflection (reflectedBody reflected_at reflected_magnitude)
open JacobiMeanZero (positiveBody negativeBody positive_at negative_at squarefree_mean_zero)
open JacobiSquarefreePeel (squarefree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Absolute value of the sum of `χ_m(-v)` over `1 ≤ v ≤ N`. -/
abbrev magnitude (N m : PTm n) : PTm n :=
  absd (ap2 (sumF (reflectedBody positiveBody)) N (pairT N (pairT m m)))
    (ap2 (sumF (reflectedBody negativeBody)) N (pairT N (pairT m m)))

private theorem part_sum_le (f : PTm 2) (N m : PTm n)
    (unit : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (p a : PTm k), Δ ⊢[PRAAx] le (inst2 f a p) one) :
    Γ ⊢[PRAAx] le (ap2 (sumF (reflectedBody f)) N (pairT N (pairT m m))) N := by
  refine le_congr (.eqRefl _) (Common.mul_one_right N) (sum_le_uniform_bound (reflectedBody f) ?_)
  ipra_enter [_hi] using [subst_pairT]
  exact le_congr (reflected_at f (Syn.shift N) (Syn.shift m) (Syn.shift m) (var 0)).eqSymm
    (.eqRefl one) (unit _ _)

/-- The unweighted bound for the square branch of the pair expansion. -/
theorem magnitude_le_length (N m : PTm n) : Γ ⊢[PRAAx] le (magnitude N m) N := by
  have pos : Γ ⊢[PRAAx] le (ap2 (sumF (reflectedBody positiveBody)) N (pairT N (pairT m m))) N :=
    part_sum_le positiveBody N m (fun p a => by
      simpa only [positive_at] using (JacobiCharacter.parts_bounded p a).andE₁)
  have neg : Γ ⊢[PRAAx] le (ap2 (sumF (reflectedBody negativeBody)) N (pairT N (pairT m m))) N :=
    part_sum_le negativeBody N m (fun p a => by
      simpa only [negative_at] using (JacobiCharacter.parts_bounded p a).andE₂)
  unfold magnitude
  exact absd_le (by ipra_le! with [pos]) (by ipra_le! with [neg])

/-- The reflected squarefree prefix admits the natural dyadic bound before clearing powers. -/
theorem squarefree_magnitude_linear (N m : PTm n) (hm : Γ ⊢[PRAAx] le two m)
    (odd : Γ ⊢[PRAAx] par m ≐ one) (free : Γ ⊢[PRAAx] squarefree m) :
    Γ ⊢[PRAAx] le (magnitude N m)
      ((TwistCharacterPowerBound.dyadicExponent m+two)*(isqrt m+one)) := by
  let j := TwistCharacterPowerBound.dyadicExponent m
  let B := isqrt m+one
  let s := DyadicCharacterReflection.start N m
  have pos := Common.pos_of_two_le hm
  have scale := TwistCharacterPowerBound.dyadic_guards m pos
  have bound := TwistDyadicIntervalBound.window_bound_of_energy (perB positiveBody) (perB negativeBody)
    s (rem N m) m (pairT m m) B j (TwistSquarefreeWindowBudget.squarefree_budget m hm odd free)
    scale.andE₁ scale.andE₂ (le_of_lt (Multiplicative.rem_lt' pos N))
    (le_of_lt (lt_isqrt_succ_sq m))
  have reduce := DyadicCharacterPrefix.window_reduce positiveBody negativeBody s N m m pos
    (squarefree_mean_zero m hm odd free)
  have read := (reflected_magnitude positiveBody negativeBody N m m (Common.one_le_of_pos pos)).eqTrans reduce
  exact le_congr read.eqSymm (.eqRefl _) bound

/-- The power-cleared bound on the literal reflected sum at an odd squarefree modulus. -/
theorem squarefree_magnitude_power (N m d : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] par m ≐ one) (free : Γ ⊢[PRAAx] squarefree m) :
    Γ ⊢[PRAAx] le (pw (magnitude N m) (two*d))
      (pw (two*succ (two*d)) (two*d)*pw m (succ d)) := by
  have pos := Common.pos_of_two_le hm
  exact TwistCharacterPowerBound.clear_exponent (magnitude N m) (TwistCharacterPowerBound.dyadicExponent m)
    (isqrt m+one) m d (squarefree_magnitude_linear N m hm odd free)
    (TwistCharacterPowerBound.dyadic_guards m pos).andE₁
    (TwistCharacterPowerBound.upper_root_square m (Common.one_le_of_pos pos)) hd

#print axioms magnitude_le_length
#print axioms squarefree_magnitude_linear
#print axioms squarefree_magnitude_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistReflectedJacobiBound
