import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernel
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale

/-!
# Identities for the exponent of the kernel on the unit circle

Let `H(w) = κ·w² + (2·κ + λ)·w + (κ - 2)` be the exponent of the kernel of
`PrimeWindowTowerKernel`, with `κ = (p + 2·d)/d` and `λ = l/d`, let `w̄` be the complex conjugate
of `w` (`GaussianRationalConjugation.point w`) and `s = w + w̄` (twice the real part of `w`).

The module proves identities between Gaussian rationals. Each is first proved for arbitrary `w`
with a defect term that is a multiple of `1 - w·w̄`; on the unit circle, `w·w̄ = 1`, the defect
term vanishes.

* `Rep`, `Rep.equal`: a Gaussian rational together with a numerator and a positive denominator
  that represent it; two canonical Gaussian rationals are equal if their cross-multiplied
  numerators are equal as Gaussian integers.
* `exponent_real_part`: for `w·w̄ = 1`,

      H(w) + conj(H(w)) = (κ·s + (2·κ + λ))·s - 4.

* `left_exponent`: for `w·w̄ = 1`, with `σ = -s` and `n₊ = (1 + w)·conj(1 + w)`,

      (κ·n₊ + λ)·σ + 4 = -((κ·s + (2·κ + λ))·s - 4).

* `left_split`: `(κ·n₊ + λ)·σ + 4 = (λ·σ + 4) + (κ·n₊)·σ` for all `w`.
* `right_split`: for `w·w̄ = 1`, with `n₋ = (1 - w)·conj(1 - w)`,

      (4·κ + λ)·s = (κ·s + (2·κ + λ))·s + (κ·n₋)·s.

Here `λ = shiftCoefficient l d` and `4·κ + λ = farCoefficient p l d`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelCircleAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add mul scale oneCode zeroCode eval_re_code eval_im_code)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalHorner (canonical canonical_unique evaluate ofGaussian_canonical
  ofGaussian_represents positive_product qadd qadd_canonical qadd_represents qmul qmul_canonical
  qmul_represents qzero represents represents_congr represents_rescale zero_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qnegative qnegative_canonical qnegative_represents qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalReciprocal (conjugate im_conjugate qone re_conjugate)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone_canonical qsub_congr rescale_to)
open GaussianReciprocalHorner (numerator_unique qadd_zero_right)
open GaussianRootAlgebra (equal equal_im equal_of_values equal_re im_add im_mul im_neg im_one
  im_scale im_zero re_add re_mul re_neg re_one re_scale re_zero)
open PrimeWindowTowerKernel

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Represented Gaussian rationals -/

/-- A Gaussian rational `q` with a Gaussian integer numerator `a` and a positive denominator `E`
that represent it: `q = a/E`. -/
structure Rep (Γ : List (Fm PTm n)) where
  q : PTm n
  a : PTm n
  E : PTm n
  pos : Γ ⊢[PRAAx] le one E
  rep : Γ ⊢[PRAAx] represents q a E

namespace Rep

/-- The representation of a Gaussian rational by its own components. -/
def raw (q : PTm n) : Rep Γ := ⟨q, rawGaussian q, rawDen q, raw_den_positive q, raw_represents q⟩

/-- The sum. -/
def plus (x y : Rep Γ) : Rep Γ :=
  ⟨qadd x.q y.q, add (scale y.E x.a) (scale x.E y.a), x.E*y.E,
    positive_product _ _ x.pos y.pos,
    qadd_represents _ _ _ _ _ (positive_product _ _ x.pos y.pos)
      (represents_rescale x.q x.a x.E y.E x.rep)
      (rescale_to y.q y.a y.E x.E (x.E*y.E) y.rep (mul_comm y.E x.E))⟩

/-- The product. -/
def times (x y : Rep Γ) : Rep Γ :=
  ⟨qmul x.q y.q, mul x.a y.a, x.E*y.E, positive_product _ _ x.pos y.pos,
    qmul_represents _ _ _ _ _ _ x.pos y.pos x.rep y.rep⟩

/-- The negative. -/
def minus (x : Rep Γ) : Rep Γ :=
  ⟨qnegative x.q, ComplexLogarithmRemainder.neg x.a, x.E, x.pos, qnegative_represents x.q x.a x.E x.rep⟩

/-- The complex conjugate. -/
def bar (x : Rep Γ) : Rep Γ :=
  ⟨point x.q, conjugate x.a, x.E, x.pos, point_represents x.q x.a x.E x.pos x.rep⟩

/-- The nonnegative fraction `A/B`. -/
def fraction (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Rep Γ :=
  ⟨radiusPoint A B, radiusNumerator A, B, hB, radius_represents A B hB⟩

/-- The natural number `t`. -/
def natural (t : PTm n) : Rep Γ :=
  ⟨naturalPoint t, scale t oneCode, one, le_refl one, natural_point_represents t⟩

/-- The number one. -/
def unity : Rep Γ := ⟨qone, oneCode, one, le_refl one, ofGaussian_represents _ _ (le_refl one)⟩

/-- The number zero. -/
def null : Rep Γ := ⟨qzero, zeroCode, one, le_refl one, zero_represents one⟩

/-- The same representation for an equal code. -/
def cast (x : Rep Γ) (r : PTm n) (e : Γ ⊢[PRAAx] x.q ≐ r) : Rep Γ :=
  ⟨r, x.a, x.E, x.pos, represents_congr e (GaussianRootAlgebra.equal_refl _) (.eqRefl _) x.rep⟩

/-- **Equality from cross-multiplied numerators.** -/
theorem equal (x y : Rep Γ) (hx : Γ ⊢[PRAAx] canonical x.q) (hy : Γ ⊢[PRAAx] canonical y.q)
    (h : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale y.E x.a) (scale x.E y.a)) :
    Γ ⊢[PRAAx] x.q ≐ y.q :=
  canonical_unique x.q y.q (scale x.E y.a) (x.E*y.E) hx hy (positive_product _ _ x.pos y.pos)
    (represents_congr (.eqRefl _) h (.eqRefl _) (represents_rescale x.q x.a x.E y.E x.rep))
    (rescale_to y.q y.a y.E x.E (x.E*y.E) y.rep (mul_comm y.E x.E))

end Rep

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

@[simp] private theorem re_radius (A : PTm n) : ZT.toZ Γ (ComplexLogarithmRemainder.re (radiusNumerator A)) = 𝔞 A := by
  rw [radiusNumerator, eval_re_code, ZT.toZ_ofNat]

@[simp] private theorem im_radius (A : PTm n) : ZT.toZ Γ (ComplexLogarithmRemainder.im (radiusNumerator A)) = 0 := by
  rw [radiusNumerator, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero]

/-- The number four. -/
def fourPoint : PTm n := naturalPoint (num 4)

/-- The coefficient `λ = l/d`. -/
def shiftCoefficient (l d : PTm n) : PTm n := radiusPoint l d

/-- The coefficient `4·κ + λ = (4·p + 8·d + l)/d`. -/
def farCoefficient (p l d : PTm n) : PTm n := radiusPoint (num 4*p+num 8*d+l) d

/-- The quadratic polynomial `(κ·s + (2·κ + λ))·s`. -/
def quadratic (p l d s : PTm n) : PTm n :=
  qmul (qadd (qmul (quadraticCoefficient p d) s) (linearCoefficient p l d)) s

/-- The square of the absolute value of `1 + w`. -/
def plusNorm (w : PTm n) : PTm n := qmul (qadd qone w) (point (qadd qone w))

/-- The square of the absolute value of `1 - w`. -/
def minusNorm (w : PTm n) : PTm n := qmul (qsub qone w) (point (qsub qone w))

/-- The quantity `(κ·n₊ + λ)·σ + 4` with `σ = -(w + w̄)` and `n₊ = |1 + w|²`. -/
def leftExponent (p l d w : PTm n) : PTm n :=
  qadd
    (qmul (qadd (qmul (quadraticCoefficient p d) (plusNorm w)) (shiftCoefficient l d))
      (qnegative (qadd w (point w))))
    fourPoint

ipra_subst fourPoint
ipra_subst shiftCoefficient
ipra_subst farCoefficient
ipra_subst quadratic
ipra_subst plusNorm
ipra_subst minusNorm
ipra_subst leftExponent

/-- The defect `1 - w·w̄`. -/
def defect (w : PTm n) : PTm n := qsub qone (qmul w (point w))

/-- On the unit circle a multiple of the defect is zero. -/
theorem defect_zero (t w : PTm n) (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] qmul t (defect w) ≐ qzero := by
  have e : Γ ⊢[PRAAx] qmul t (defect w) ≐ qmul t (qsub qone qone) :=
    qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) unit)
  let L : Rep Γ := (Rep.raw t).times (Rep.unity.plus Rep.unity.minus)
  have z : Γ ⊢[PRAAx] L.q ≐ (Rep.null (Γ := Γ)).q := by
    apply Rep.equal L Rep.null (qmul_canonical _ _) (ofGaussian_canonical _ _ (le_refl one))
    apply equal_of_values <;>
      simp only [L, Rep.raw, Rep.times, Rep.plus, Rep.minus, Rep.unity, Rep.null, re_add, im_add,
        re_mul, im_mul, re_scale, im_scale, re_neg, im_neg, re_one, im_one, re_zero, im_zero] <;>
      ipra_simps <;> ring
  exact e.eqTrans z

/-- Remove a defect term on the unit circle. -/
theorem drop_defect (x t w : PTm n) (hx : Γ ⊢[PRAAx] canonical x)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] qadd x (qmul t (defect w)) ≐ x :=
  (qadd_congr (.eqRefl _) (defect_zero t w unit)).eqTrans (qadd_zero_right x hx)

section Identities

variable (p l d w : PTm n)

/-- The representation of `κ`. -/
private def kappa (hd : Γ ⊢[PRAAx] le one d) : Rep Γ := Rep.fraction (p+two*d) d hd

/-- The representation of `2·κ + λ`. -/
private def slope (hd : Γ ⊢[PRAAx] le one d) : Rep Γ := Rep.fraction (two*p+num 4*d+l) d hd

/-- The representation of `w + w̄`. -/
private def trace : Rep Γ := (Rep.raw w).plus (Rep.raw w).bar

/-- The representation of the defect. -/
private def gap : Rep Γ := Rep.unity.plus ((Rep.raw w).times (Rep.raw w).bar).minus

/-- The representation of `(κ·s + (2·κ + λ))·s`. -/
private def quad (hd : Γ ⊢[PRAAx] le one d) : Rep Γ :=
  (((kappa p d hd).times (trace w)).plus (slope p l d hd)).times (trace w)

/-- The representation of the exponent in Horner form. -/
private def hornerRep (hd : Γ ⊢[PRAAx] le one d) : Rep Γ :=
  ((((kappa p d hd).times (Rep.raw w)).plus (slope p l d hd)).times (Rep.raw w)).plus
    (Rep.fraction p d hd)

/-- **Twice the real part of the exponent, with the defect.** -/
theorem exponent_real_part_defect (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx]
      qadd (evaluate (exponentTable p l d) w) (point (evaluate (exponentTable p l d) w)) ≐
        qadd (qsub (quadratic p l d (qadd w (point w))) fourPoint)
          (qmul (qadd (quadraticCoefficient p d) (quadraticCoefficient p d)) (defect w)) := by
  let h : Rep Γ := (hornerRep p l d w hd).cast (evaluate (exponentTable p l d) w)
    (exponent_evaluation p l d w hd).eqSymm
  let L : Rep Γ := h.plus h.bar
  let R : Rep Γ := ((quad p l d w hd).plus (Rep.natural (num 4)).minus).plus
    (((kappa p d hd).plus (kappa p d hd)).times (gap w))
  have e : Γ ⊢[PRAAx] L.q ≐ R.q := by
    apply Rep.equal L R (qadd_canonical _ _) (qadd_canonical _ _)
    apply equal_of_values <;>
      simp only [L, R, h, hornerRep, quad, kappa, slope, trace, gap, Rep.raw, Rep.times,
        Rep.plus, Rep.minus, Rep.bar, Rep.fraction, Rep.natural, Rep.unity, Rep.cast,
        re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg, re_one, im_one,
        re_conjugate, im_conjugate, re_radius, im_radius] <;>
      ipra_simps <;> ring
  exact e

/-- **Twice the real part of the exponent on the unit circle.**
`H(w) + conj(H(w)) = (κ·s + (2·κ + λ))·s - 4` for `w·w̄ = 1` and `s = w + w̄`. -/
theorem exponent_real_part (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx]
      qadd (evaluate (exponentTable p l d) w) (point (evaluate (exponentTable p l d) w)) ≐
        qsub (quadratic p l d (qadd w (point w))) fourPoint :=
  (exponent_real_part_defect p l d w hd).eqTrans
    (drop_defect _ _ w (qadd_canonical _ _) unit)

/-- The representation of `λ`. -/
private def shift (hd : Γ ⊢[PRAAx] le one d) : Rep Γ := Rep.fraction l d hd

/-- The representation of `|1 + w|²`. -/
private def plusRep : Rep Γ :=
  (Rep.unity.plus (Rep.raw w)).times (Rep.unity.plus (Rep.raw w)).bar

/-- The representation of `|1 - w|²`. -/
private def minusRep : Rep Γ :=
  (Rep.unity.plus (Rep.raw w).minus).times (Rep.unity.plus (Rep.raw w).minus).bar

/-- The representation of `(κ·n₊ + λ)·σ + 4`. -/
private def leftRep (hd : Γ ⊢[PRAAx] le one d) : Rep Γ :=
  ((((kappa p d hd).times (plusRep w)).plus (shift l d hd)).times (trace w).minus).plus
    (Rep.natural (num 4))

/-- **The exponent on the left half circle, with the defect.** -/
theorem left_exponent_defect (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] leftExponent p l d w ≐
      qadd (qnegative (qsub (quadratic p l d (qadd w (point w))) fourPoint))
        (qmul (qmul (quadraticCoefficient p d) (qadd w (point w))) (defect w)) := by
  let L : Rep Γ := leftRep p l d w hd
  let R : Rep Γ := ((quad p l d w hd).plus (Rep.natural (num 4)).minus).minus.plus
    (((kappa p d hd).times (trace w)).times (gap w))
  have e : Γ ⊢[PRAAx] L.q ≐ R.q := by
    apply Rep.equal L R (qadd_canonical _ _) (qadd_canonical _ _)
    apply equal_of_values <;>
      simp only [L, R, leftRep, plusRep, shift, quad, kappa, slope, trace, gap, Rep.raw,
        Rep.times, Rep.plus, Rep.minus, Rep.bar, Rep.fraction, Rep.natural, Rep.unity,
        re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg, re_one, im_one,
        re_conjugate, im_conjugate, re_radius, im_radius] <;>
      ipra_simps <;> ring
  exact e

/-- **The exponent on the left half circle.** For `w·w̄ = 1`:
`(κ·n₊ + λ)·σ + 4 = -((κ·s + (2·κ + λ))·s - 4)`. -/
theorem left_exponent (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] leftExponent p l d w ≐
      qnegative (qsub (quadratic p l d (qadd w (point w))) fourPoint) :=
  (left_exponent_defect p l d w hd).eqTrans
    (drop_defect _ _ w (qnegative_canonical _) unit)

/-- **The two parts of the exponent on the left half circle.**
`(κ·n₊ + λ)·σ + 4 = (λ·σ + 4) + (κ·n₊)·σ`. -/
theorem left_split (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] leftExponent p l d w ≐
      qadd (qadd (qmul (shiftCoefficient l d) (qnegative (qadd w (point w)))) fourPoint)
        (qmul (qmul (quadraticCoefficient p d) (plusNorm w)) (qnegative (qadd w (point w)))) := by
  let L : Rep Γ := leftRep p l d w hd
  let R : Rep Γ := (((shift l d hd).times (trace w).minus).plus (Rep.natural (num 4))).plus
    (((kappa p d hd).times (plusRep w)).times (trace w).minus)
  have e : Γ ⊢[PRAAx] L.q ≐ R.q := by
    apply Rep.equal L R (qadd_canonical _ _) (qadd_canonical _ _)
    apply equal_of_values <;>
      simp only [L, R, leftRep, plusRep, shift, kappa, trace, Rep.raw,
        Rep.times, Rep.plus, Rep.minus, Rep.bar, Rep.fraction, Rep.natural, Rep.unity,
        re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg, re_one, im_one,
        re_conjugate, im_conjugate, re_radius, im_radius] <;>
      ipra_simps <;> ring
  exact e

/-- **The exponent on the right half circle, with the defect.** -/
theorem right_split_defect (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (farCoefficient p l d) (qadd w (point w)) ≐
      qadd
        (qadd (quadratic p l d (qadd w (point w)))
          (qmul (qmul (quadraticCoefficient p d) (minusNorm w)) (qadd w (point w))))
        (qmul (qmul (quadraticCoefficient p d) (qadd w (point w))) (defect w)) := by
  let L : Rep Γ := (Rep.fraction (num 4*p+num 8*d+l) d hd).times (trace w)
  let R : Rep Γ := ((quad p l d w hd).plus
      (((kappa p d hd).times (minusRep w)).times (trace w))).plus
    (((kappa p d hd).times (trace w)).times (gap w))
  have e : Γ ⊢[PRAAx] L.q ≐ R.q := by
    apply Rep.equal L R (qmul_canonical _ _) (qadd_canonical _ _)
    apply equal_of_values <;>
      simp only [L, R, minusRep, quad, kappa, slope, trace, gap, Rep.raw,
        Rep.times, Rep.plus, Rep.minus, Rep.bar, Rep.fraction, Rep.natural, Rep.unity,
        re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg, re_one, im_one,
        re_conjugate, im_conjugate, re_radius, im_radius] <;>
      ipra_simps <;> ring
  exact e

/-- **The exponent on the right half circle.** For `w·w̄ = 1`:
`(4·κ + λ)·s = (κ·s + (2·κ + λ))·s + (κ·n₋)·s`. -/
theorem right_split (hd : Γ ⊢[PRAAx] le one d)
    (unit : Γ ⊢[PRAAx] qmul w (point w) ≐ qone) :
    Γ ⊢[PRAAx] qmul (farCoefficient p l d) (qadd w (point w)) ≐
      qadd (quadratic p l d (qadd w (point w)))
        (qmul (qmul (quadraticCoefficient p d) (minusNorm w)) (qadd w (point w))) :=
  (right_split_defect p l d w hd).eqTrans (drop_defect _ _ w (qadd_canonical _ _) unit)

end Identities

/-- `b + (a - b) = a` for canonical `a`. -/
theorem qadd_qsub_cancel (a b : PTm n) (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qadd b (qsub a b) ≐ a := by
  let L : Rep Γ := (Rep.raw b).plus ((Rep.raw a).plus (Rep.raw b).minus)
  have e : Γ ⊢[PRAAx] L.q ≐ (Rep.raw (Γ := Γ) a).q := by
    apply Rep.equal L (Rep.raw a) (qadd_canonical _ _) ha
    apply equal_of_values <;>
      simp only [L, Rep.raw, Rep.plus, Rep.minus, re_add, im_add, re_scale, im_scale, re_neg,
        im_neg] <;>
      ipra_simps <;> ring
  exact e

/-- `a + (-a) = 0`. -/
theorem add_negative_cancel (a : PTm n) : Γ ⊢[PRAAx] qadd a (qnegative a) ≐ qzero := by
  let L : Rep Γ := (Rep.raw a).plus (Rep.raw a).minus
  have e : Γ ⊢[PRAAx] L.q ≐ (Rep.null (Γ := Γ)).q := by
    apply Rep.equal L Rep.null (qadd_canonical _ _) (ofGaussian_canonical _ _ (le_refl one))
    apply equal_of_values <;>
      simp only [L, Rep.raw, Rep.plus, Rep.minus, Rep.null, re_add, im_add, re_scale, im_scale,
        re_neg, im_neg, re_zero, im_zero] <;>
      ipra_simps <;> ring
  exact e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelCircleAlgebra
