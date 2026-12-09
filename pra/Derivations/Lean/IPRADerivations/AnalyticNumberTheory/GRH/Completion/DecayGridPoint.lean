import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgePower
import IPRADerivations.Foundations.PowerTactics

/-!
# The point conditions of the Mellin quadrature at the Mellin point

`DecayScheduleSmall.ready_of_point` and the scheduled twisted identity
(`DecayScheduleFeasible.mellin_against_twisted_decay_scheduled`) ask, at the Mellin numerator
`z = mellinPoint a b j (bH) b = −(b·a + i·b·(j − bH))` and the denominator `B = b²` (so `z/B = −s`,
`s = a/b + i·(j − bH)/b`), for the four point conditions `hpoint`:

* `separated z B`: `1 ≤ B` and `1 ≤ |z|²`;
* `separated (z + B) B`: `1 ≤ |z + B|²` (that is `s ≠ 1`);
* `source (z + B) R B 1` and `source (z + 2B) R B 1`: `|z + B| ≤ R·B` and `|z + 2B| ≤ R·B`.

This module proves them from `1 ≤ b` and `b < a` alone, with the explicit radius

  `pointRadius a b j H = a + j + bH + 2b`.

* `sq_le_normSq`: `(Re c)² = t²` gives `t² ≤ |c|²` (the imaginary square is a natural number).
* `re_point`, `re_shifted`: `Re z = −b·a`, `Re(y + B) = Re y + B`.
* `point_separated`: `|z|² ≥ (ba)² ≥ 1`. `shifted_separated`: `Re(z + B) = −b(a − b)`, so
  `|z + B|² ≥ b²(a − b)² ≥ 1` (here `a > b` is used).
* `point_bounded`: `|z| ≤ b·a + b·(j + bH)` (triangle inequality on the two Gaussian scalings, and
  `|j − bH| ≤ j + bH`); hence `|z + B| ≤ |z| + B` and `|z + 2B| ≤ |z| + 2B`, and
  `b·a + b·(j + bH) + 2b² = b·R ≤ R·b²`.
* `point_ready`: the four conditions, in the shape of `hpoint`, with `R = pointRadius a b j H`;
  `radius_positive`: `1 ≤ R`.

Not proved here: nothing is assumed beyond `1 ≤ b` and `b < a`. The conditions `a ≤ 3b`,
`j ≤ 2bH` of the scheduled theorem are not needed for the point conditions (the radius grows with
`j` and `H`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (re im normSq bounded normSq_eval normSq_code normSq_one bounded_add
  bounded_scale bounded_neg bounded_mono)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open MellinBridgePower (mellinPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The radius `R = a + j + bH + 2b` of the two shifted Mellin points. -/
def pointRadius (a b j H : PTm n) : PTm n := a+j+b*H+two*b

/-- **A real part gives a lower bound of the squared norm.** -/
theorem sq_le_normSq (c t : PTm n) (h : ZT.toZ Γ (re c) ^ 2 = (𝔞 t) ^ 2) :
    Γ ⊢[PRAAx] le (t*t) (normSq c) := by
  refine le_of_eq_add (d := ad (im c).pos (im c).neg * ad (im c).pos (im c).neg) ?_
  have e₁ := normSq_eval (Γ := Γ) c
  have e₂ := sq_nat (Γ := Γ) (im c)
  rw [ZT.toZ_sq] at e₂
  ipra_lc e₁ + h + e₂

/-- `Re z = −b·a` at the Mellin point. -/
theorem re_point (a b j H : PTm n) :
    ZT.toZ Γ (re (mellinPoint a b j (b*H) b)) = -(𝔞 b*𝔞 a) := by
  simp only [mellinPoint, PrimeRemainderMellinEulerPower.spectralNumerator, GaussianRootAlgebra.re_neg,
    GaussianRootAlgebra.re_add, GaussianRootAlgebra.re_scale, GaussianDominantPairAlgebra.radiusNumerator,
    ComplexPhase.numerator, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat]
  ipra_lc

/-- `Re(y + B) = Re y + B`. -/
theorem re_shifted (y D : PTm n) : ZT.toZ Γ (re (shifted y D)) = ZT.toZ Γ (re y)+𝔞 D := by
  simp only [shifted, GaussianGammaEulerHeadLower.translated, GaussianRootAlgebra.re_add,
    GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one]
  ipra_lc

/-- **The Mellin point is separated from `0`.** -/
theorem point_separated (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] separated (mellinPoint a b j (b*H) b) (b*b) := by
  have hba : Γ ⊢[PRAAx] le one (b*a) := Common.one_le_mul _ _ hb (le_trans hb (le_of_lt ha))
  have h : ZT.toZ Γ (re (mellinPoint a b j (b*H) b)) ^ 2 = (𝔞 (b*a)) ^ 2 := by
    rw [re_point]; ipra_lc
  exact .andI (Common.one_le_mul _ _ hb hb) (le_trans (Common.one_le_mul _ _ hba hba) (sq_le_normSq _ _ h))

/-- **The shifted Mellin point is separated from `0`** (`s ≠ 1`, from `a > b`). -/
theorem shifted_separated (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] separated (shifted (mellinPoint a b j (b*H) b) (b*b)) (b*b) := by
  have ea := natEq (eq_add_of_le ha)
  have ht : Γ ⊢[PRAAx] le one (b*succ (monus a (succ b))) := Common.one_le_mul _ _ hb (Common.one_le_succ _)
  have h : ZT.toZ Γ (re (shifted (mellinPoint a b j (b*H) b) (b*b))) ^ 2 = (𝔞 (b*succ (monus a (succ b)))) ^ 2 := by
    rw [re_shifted, re_point]
    ipra_lc (𝔞 b*𝔞 b*(𝔞 a-𝔞 b+1+𝔞 (monus a (succ b))))*ea
  exact .andI (Common.one_le_mul _ _ hb hb) (le_trans (Common.one_le_mul _ _ ht ht) (sq_le_normSq _ _ h))

/-- `|j − bH| ≤ j + bH` for the phase numerator. -/
theorem phase_bounded (j K : PTm n) : Γ ⊢[PRAAx] bounded (ComplexPhase.numerator j K) (j+K) := by
  have e₀ : Groth.ι (Q.mk Γ (normSq (ComplexPhase.numerator j K))) =
      (Groth.ι (Q.mk Γ j)-Groth.ι (Q.mk Γ K)) ^ 2 := by
    rw [ComplexPhase.numerator, normSq_code, ZT.toZ_ofNat, toZ_def]
    ipra_lc
  exact le_of_eq_add (d := num 4*j*K) (by ipra_lc -e₀)

/-- **The Mellin point is bounded**: `|z| ≤ b·a + b·(j + bH)`. -/
theorem point_bounded (a b j H : PTm n) :
    Γ ⊢[PRAAx] bounded (mellinPoint a b j (b*H) b) (b*a+b*(j+b*H)) := by
  have hA : Γ ⊢[PRAAx] bounded (GaussianDominantPairAlgebra.radiusNumerator a) a :=
    le_congr (GaussianDominantPairAlgebra.radius_numerator_norm a).eqSymm (.eqRefl _) (le_refl _)
  exact bounded_neg (bounded_add (bounded_scale b hA) (bounded_scale b (phase_bounded j (b*H))))

/-- The translation by `B` is bounded by `B`. -/
theorem translation_bounded (D : PTm n) :
    Γ ⊢[PRAAx] bounded (ComplexLogarithmRemainder.scale (D*one) ComplexLogarithmRemainder.oneCode) ((D*one)*one) :=
  bounded_scale (D*one) (le_congr (normSq_one).eqSymm (Common.mul_one_right one).eqSymm (le_refl one))

theorem radius_positive (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (pointRadius a b j H) := by
  show Γ ⊢[PRAAx] le one (a+j+b*H+two*b)
  ipra_le! with [hb]

/-- `b·a + b·(j + bH) + 2b² ≤ R·b²`. -/
theorem radius_large (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (b*a+b*(j+b*H)+(b*b*one)*one+(b*b*one)*one) (pointRadius a b j H*(b*b)) := by
  show Γ ⊢[PRAAx] le (b*a+b*(j+b*H)+(b*b*one)*one+(b*b*one)*one) ((a+j+b*H+two*b)*(b*b))
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left ((a+j+b*H+two*b)*b) hb)

/-- **The four point conditions of `ready`** at the Mellin point, with the radius `pointRadius`. -/
theorem point_ready (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] separated (mellinPoint a b j (b*H) b) (b*b) ⋏
      separated (shifted (mellinPoint a b j (b*H) b) (b*b)) (b*b) ⋏
      GaussianEulerExponentCompactBounds.source (shifted (mellinPoint a b j (b*H) b) (b*b))
        (pointRadius a b j H) (b*b) one ⋏
      GaussianEulerExponentCompactBounds.source (shifted (shifted (mellinPoint a b j (b*H) b) (b*b)) (b*b))
        (pointRadius a b j H) (b*b) one := by
  let z := mellinPoint a b j (b*H) b
  let D := b*b
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hb hb
  have hz := point_bounded (Γ := Γ) a b j H
  have hY : Γ ⊢[PRAAx] bounded (shifted z D) (b*a+b*(j+b*H)+(D*one)*one) :=
    bounded_add hz (translation_bounded D)
  have hY' : Γ ⊢[PRAAx] bounded (shifted (shifted z D) D) (b*a+b*(j+b*H)+(D*one)*one+(D*one)*one) :=
    bounded_add hY (translation_bounded D)
  have big := radius_large a b j H hb
  have s₁ : Γ ⊢[PRAAx] bounded (shifted z D) (pointRadius a b j H*D) :=
    bounded_mono hY (le_trans (le_add_right _ _) big)
  have s₂ : Γ ⊢[PRAAx] bounded (shifted (shifted z D) D) (pointRadius a b j H*D) := bounded_mono hY' big
  exact .andI (point_separated a b j H hb ha) (.andI (shifted_separated a b j H hb ha)
    (.andI (.andI hD (.andI (le_refl one) s₁)) (.andI hD (.andI (le_refl one) s₂))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridPoint
