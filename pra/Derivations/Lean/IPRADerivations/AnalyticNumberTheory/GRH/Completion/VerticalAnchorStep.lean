import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermOverlap
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialImaginaryAxisLower
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-!
# The step constant of the anchor factor off the real axis: `|E_K(κ/2)| ≥ 1 − 2^-p`

Notation of `AnchorScalarStep`: the step constant of the anchor family is
`stepConstant κ K = E_K(κ/2)`, `E_K(q) = scalarSum q K`, `K = anchorDegree R p`
(`= rectangleCutoff R p`), and the anchor value of the stage `t` is `lam0·st^t`. On the real
segment `κ/2 = −A/B` and the step constant is a positive real `≥ (2^p − 1)/(2^p·3^R)`
(`AnchorScalarStep`). Along a path that leaves the real axis vertically the rate `κ/2` is purely
imaginary (`GaussianExponentialImaginaryAxis.imaginary`: `conj (κ/2) ≐ −κ/2`); the step constant is
then a complex number of modulus almost one, and
`GaussianExponentialImaginaryAxisLower.imaginary_axis_lower` gives the lower bound without the
factor `3^R`.

## Results

* `step_constant_lower_rate`: **`|stepConstant κ (anchorDegree R p)| ≥ (2^p − 1)/2^p`** when `κ/2`
  is purely imaginary and `|κ/2| ≤ R`;
  `step_constant_lower`: the same from `κ` purely imaginary and `|κ| ≤ R`;
* `step_power_lower_rate`, `step_power_lower`: `|st^t| ≥ (2^p − 1)^t/(2^p)^t`;
* `power_three`: `(2^p)^t ≤ 3·(2^p − 1)^t` for `t + 1 ≤ 2^p`, `1 ≤ p`;
  `power_six`: `(2^p)^t ≤ 6·(2^p − 1)^t` for `t ≤ 2^p`, `1 ≤ p`;
  `power_two`: `(2^p)^t ≤ 2·(2^p − 1)^t` for `2·t ≤ 2^p`;
* `step_power_third`: **`|st^t| ≥ 1/3`** for `t + 1 ≤ 2^p`, `1 ≤ p`;
  `step_power_sixth`: `|st^t| ≥ 1/6` for `t ≤ 2^p`, `1 ≤ p` (the range of
  `VerticalDominationPower.step_power_three`);
  `step_power_half`: `|st^t| ≥ 1/2` for `2·t ≤ 2^p`.

The numerator `2^p − 1` is the term `monus (pw two p) one`. No sign and no reality of the step
constant is asserted: off the axis it is not real.

Not proved here: that the rate is purely imaginary (`himag`), `1 ≤ R`, `|κ| ≤ R` (or `|κ/2| ≤ R`)
and, where stated, `1 ≤ p` and the range of `t` are hypotheses. For a rate with nonzero real and
imaginary parts nothing is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAnchorStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialImaginaryAxis (imaginary)
open GaussianExponentialImaginaryAxisLower (imaginary_axis_lower)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_mono power_lower)
open AnchorGermOverlap (stepConstant anchorDegree half_rate_bound)
open VerticalDominationPower (half_imaginary euler_three ratio_three ratio_two)
open RealSegmentPower (decay_split)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The step constant -/

/-- **`|stepConstant κ (anchorDegree R p)| ≥ (2^p − 1)/2^p`** when `κ/2` is purely imaginary and
`|κ/2| ≤ R`. -/
theorem step_constant_lower_rate (κ R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hκ : Γ ⊢[PRAAx] bounded (qmul κ LogDerivGermOverlap.half) R one)
    (himag : Γ ⊢[PRAAx] imaginary (qmul κ LogDerivGermOverlap.half)) :
    Γ ⊢[PRAAx] lower (stepConstant κ (anchorDegree R p)) (monus (pw two p) one) (pw two p) :=
  imaginary_axis_lower (qmul κ LogDerivGermOverlap.half) R p hR hκ himag

/-- `|stepConstant κ (anchorDegree R p)| ≥ (2^p − 1)/2^p` when `κ` is purely imaginary and
`|κ| ≤ R`. -/
theorem step_constant_lower (κ R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hκ : Γ ⊢[PRAAx] bounded κ R one) (himag : Γ ⊢[PRAAx] imaginary κ) :
    Γ ⊢[PRAAx] lower (stepConstant κ (anchorDegree R p)) (monus (pw two p) one) (pw two p) :=
  step_constant_lower_rate κ R p hR (half_rate_bound κ R hκ) (half_imaginary κ himag)

/-- `|st^t| ≥ (2^p − 1)^t/(2^p)^t` when `κ/2` is purely imaginary and `|κ/2| ≤ R`. -/
theorem step_power_lower_rate (κ R p t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hκ : Γ ⊢[PRAAx] bounded (qmul κ LogDerivGermOverlap.half) R one)
    (himag : Γ ⊢[PRAAx] imaginary (qmul κ LogDerivGermOverlap.half)) :
    Γ ⊢[PRAAx] lower (power (stepConstant κ (anchorDegree R p)) t)
      (pw (monus (pw two p) one) t) (pw (pw two p) t) :=
  power_lower _ _ _ t (pw_one_le Common.one_le_two p) (step_constant_lower_rate κ R p hR hκ himag)

/-- `|st^t| ≥ (2^p − 1)^t/(2^p)^t` when `κ` is purely imaginary and `|κ| ≤ R`. -/
theorem step_power_lower (κ R p t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hκ : Γ ⊢[PRAAx] bounded κ R one) (himag : Γ ⊢[PRAAx] imaginary κ) :
    Γ ⊢[PRAAx] lower (power (stepConstant κ (anchorDegree R p)) t)
      (pw (monus (pw two p) one) t) (pw (pw two p) t) :=
  step_power_lower_rate κ R p t hR (half_rate_bound κ R hκ) (half_imaginary κ himag)

/-! ### `(1 − 2^-p)^t` on `t < 2^p` steps -/

/-- `(2^p − 1) + 1 = 2^p`. -/
theorem predecessor_succ (p : PTm n) :
    Γ ⊢[PRAAx] monus (pw two p) one+one ≐ pw two p := by
  have e := eq_add_of_le (pw_one_le (Γ := Γ) Common.one_le_two p)
  exact (e.eqTrans (add_comm _ _)).eqSymm

/-- `(2^p)^t ≤ 3·(2^p − 1)^t` for `t + 1 ≤ 2^p`, `1 ≤ p`. -/
theorem power_three (p t : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ht : Γ ⊢[PRAAx] le (t+one) (pw two p)) :
    Γ ⊢[PRAAx] le (pw (pw two p) t) (num 3*pw (monus (pw two p) one) t) := by
  have e := predecessor_succ (Γ := Γ) p
  have h2 : Γ ⊢[PRAAx] le two (pw two p) :=
    le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  have hS : Γ ⊢[PRAAx] le one (monus (pw two p) one) := by ipra_le! with [h2, e]
  have htS : Γ ⊢[PRAAx] le t (monus (pw two p) one) := by ipra_le! with [ht, e]
  exact le_congr (congrAp2 powF (.eqRefl t) e) (.eqRefl _)
    (ratio_three (monus (pw two p) one) t hS htS)

/-- `(2^p)^t ≤ 6·(2^p − 1)^t` for `t ≤ 2^p`, `1 ≤ p`. -/
theorem power_six (p t : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ht : Γ ⊢[PRAAx] le t (pw two p)) :
    Γ ⊢[PRAAx] le (pw (pw two p) t) (num 6*pw (monus (pw two p) one) t) := by
  let M := monus (pw two p) one
  have e : Γ ⊢[PRAAx] M+one ≐ pw two p := predecessor_succ p
  have h2 : Γ ⊢[PRAAx] le two (pw two p) :=
    le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  have hS : Γ ⊢[PRAAx] le one M := by ipra_le! with [h2, e]
  have hM : Γ ⊢[PRAAx] le (M+one) (two*M) := by ipra_le! with [hS]
  have e3 : Γ ⊢[PRAAx] le (pw (M+one) M) (num 3*pw M M) :=
    le_congr (congrAp2 powF (.eqRefl M) (succ_eq_add_one M)) (.eqRefl _) (euler_three M hS)
  have blk : Γ ⊢[PRAAx] le (pw (M+one) (M+one)) (num 6*pw M (M+one)) :=
    le_congr
      ((congrMul (.eqRefl _) (pw_one (M+one)).eqSymm).eqTrans (pw_add (M+one) M one).eqSymm)
      ((by ipra_ring : Γ ⊢[PRAAx] (num 3*pw M M)*(two*M) ≐ num 6*(pw M M*M)).eqTrans
        (congrMul (.eqRefl _)
          ((congrMul (.eqRefl _) (pw_one M).eqSymm).eqTrans (pw_add M M one).eqSymm)))
      (le_mul_mono e3 hM)
  have split := decay_split M one (M+one) t (monus (M+one) t) (num 6) hS
    (eq_add_of_le (le_congr (.eqRefl _) e.eqSymm ht)) blk
  exact le_congr (congrAp2 powF (.eqRefl t) e) (.eqRefl _) split

/-- `(2^p)^t ≤ 2·(2^p − 1)^t` for `2·t ≤ 2^p`. -/
theorem power_two (p t : PTm n) (ht : Γ ⊢[PRAAx] le (two*t) (pw two p)) :
    Γ ⊢[PRAAx] le (pw (pw two p) t) (two*pw (monus (pw two p) one) t) := by
  have e := predecessor_succ (Γ := Γ) p
  exact le_congr (congrAp2 powF (.eqRefl t) e) (.eqRefl _)
    (ratio_two (monus (pw two p) one) t (le_congr (.eqRefl _) e.eqSymm ht))

/-- `1 ≤ (2^p)^t`. -/
theorem power_den_positive (p t : PTm n) : Γ ⊢[PRAAx] le one (pw (pw two p) t) :=
  pw_one_le (pw_one_le Common.one_le_two p) t

/-- **`|st^t| ≥ 1/3`** for `t + 1 ≤ 2^p`, `1 ≤ p`, when `κ` is purely imaginary and `|κ| ≤ R`. -/
theorem step_power_third (κ R p t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hκ : Γ ⊢[PRAAx] bounded κ R one) (himag : Γ ⊢[PRAAx] imaginary κ)
    (hp : Γ ⊢[PRAAx] le one p) (ht : Γ ⊢[PRAAx] le (t+one) (pw two p)) :
    Γ ⊢[PRAAx] lower (power (stepConstant κ (anchorDegree R p)) t) one (num 3) :=
  lower_mono _ _ _ one (num 3) (power_den_positive p t) (by ipra_pos)
    (le_congr (one_mul _).eqSymm (mul_comm _ _) (power_three p t hp ht))
    (step_power_lower κ R p t hR hκ himag)

/-- `|st^t| ≥ 1/6` for `t ≤ 2^p`, `1 ≤ p`, when `κ` is purely imaginary and `|κ| ≤ R`. -/
theorem step_power_sixth (κ R p t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hκ : Γ ⊢[PRAAx] bounded κ R one) (himag : Γ ⊢[PRAAx] imaginary κ)
    (hp : Γ ⊢[PRAAx] le one p) (ht : Γ ⊢[PRAAx] le t (pw two p)) :
    Γ ⊢[PRAAx] lower (power (stepConstant κ (anchorDegree R p)) t) one (num 6) :=
  lower_mono _ _ _ one (num 6) (power_den_positive p t) (by ipra_pos)
    (le_congr (one_mul _).eqSymm (mul_comm _ _) (power_six p t hp ht))
    (step_power_lower κ R p t hR hκ himag)

/-- `|st^t| ≥ 1/2` for `2·t ≤ 2^p`, when `κ` is purely imaginary and `|κ| ≤ R`. -/
theorem step_power_half (κ R p t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hκ : Γ ⊢[PRAAx] bounded κ R one) (himag : Γ ⊢[PRAAx] imaginary κ)
    (ht : Γ ⊢[PRAAx] le (two*t) (pw two p)) :
    Γ ⊢[PRAAx] lower (power (stepConstant κ (anchorDegree R p)) t) one two :=
  lower_mono _ _ _ one two (power_den_positive p t) Common.one_le_two
    (le_congr (one_mul _).eqSymm (mul_comm _ _) (power_two p t ht))
    (step_power_lower κ R p t hR hκ himag)

#print axioms step_constant_lower_rate
#print axioms step_constant_lower
#print axioms step_power_lower_rate
#print axioms step_power_lower
#print axioms power_three
#print axioms power_six
#print axioms power_two
#print axioms step_power_third
#print axioms step_power_sixth
#print axioms step_power_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalAnchorStep
