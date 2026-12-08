import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerExponentOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircleHalves

/-!
# The exponent of one row of the head table against the exponent of the kernel

Let `w` be a Gaussian rational with the denominator `D = rawDen w` and the numerator
`r = rePos w - reNeg w` of its real part, let `A/F ≥ 0` and `X ≥ 1`, and let

    h = -((A/F)·(w/X)).

For `A/F = log t` this is the exponent of `t^(-(z - c))` at `z = c + w/X`. Let
`ρ = realExponent p l d w = (κ·s + (2·κ + λ))·s - 4`, `s = 2·Re w`, be twice the real part of the
exponent of the kernel. Then `-(h + h̄ + ρ)` is the real number `G/(F·X·d·D²)` with

    G = 2·r·A·d·D + 4·F·X·d·D² - (2·r·(p + 2·d) + (2·p + 4·d + l)·D)·(2·r)·F·X.

* `sum_conditions`: `h + h̄ + ρ` is a nonpositive real if `G ≥ 0`, and it is at most
  `R = circleRadius p l d` in absolute value if moreover `G ≤ R·(F·X·d·D²)`.
* `right_sign`, `left_sign`: the hypotheses `Re w ≥ 0` and `Re w ≤ 0` in the form used on the circle
  (`positive (w + w̄)`, `positive (-(w + w̄))`) as `reNeg w ≤ rePos w` and `rePos w ≤ reNeg w`.

The numbers `r` and `G` are integers, written in the ring of differences; `G ≥ 0` is
`Nonneg Γ (orderGap …)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftOrder

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_im_code eval_re_code)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalL1 (rawDen raw_den_positive rawGaussian)
open GaussianRationalMetric (bounded qnegative qnegative_canonical)
open GaussianRationalReciprocal (im_conjugate re_conjugate)
open GaussianRootAlgebra (im_add im_mul im_neg im_one im_scale re_add re_mul re_neg re_one re_scale)
open RationalSupMetric (denominatorOf numeratorOf)
open PrimeWindowTowerExponentOrder (nonneg_of_eq rep_bounded rep_positive)
open PrimeWindowTowerKernelCircle (circleRadius realExponent)
open PrimeWindowTowerKernelCircleAlgebra (Rep)
open PrimeWindowTowerTransferRounding (reNeg rePos)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## The two halves as inequalities between natural numbers -/

/-- `w + w̄` as a represented number. -/
private def traceRep (w : PTm n) : Rep Γ := (Rep.raw w).plus (Rep.raw w).bar

/-- The real part of the numerator of `w`, as a difference. -/
theorem raw_real (w : PTm n) :
    ZT.toZ Γ (ComplexLogarithmRemainder.re (rawGaussian w)) = 𝔞 (rePos w)-𝔞 (reNeg w) := rfl

/-- `Re w ≥ 0` as an inequality between natural numbers. -/
theorem right_sign (w : PTm n) (h : Γ ⊢[PRAAx] positive (qadd w (point w))) :
    Γ ⊢[PRAAx] le (reNeg w) (rePos w) := by
  let x : Rep Γ := traceRep w
  let a := fstT (qadd w (point w))
  have hD := raw_den_positive (Γ := Γ) w
  have hB := RationalArgmin.denominator_positive (Γ := Γ) a
  have sgn : Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos := h.andE₂
  have e := ZT.toZ_eq x.rep.andE₁
  simp only [x, traceRep, Rep.plus, Rep.bar, Rep.raw, ZT.toZ_mul, ZT.toZ_ofNat, re_add, re_scale,
    re_conjugate, raw_real, Q.mk_mul, map_mul] at e
  simp only [ZT.toZ] at e
  apply Common.mul_cancel_le
    (positive_product _ _ (positive_product _ _ Common.one_le_two hD) hB)
  ipra_le (𝔞 (rawDen w)*𝔞 (rawDen w))*sl sgn with e

/-- `Re w ≤ 0` as an inequality between natural numbers. -/
theorem left_sign (w : PTm n) (h : Γ ⊢[PRAAx] positive (qnegative (qadd w (point w)))) :
    Γ ⊢[PRAAx] le (rePos w) (reNeg w) := by
  let x : Rep Γ := (traceRep w).minus
  let a := fstT (qnegative (qadd w (point w)))
  have hD := raw_den_positive (Γ := Γ) w
  have hB := RationalArgmin.denominator_positive (Γ := Γ) a
  have sgn : Γ ⊢[PRAAx] le (numeratorOf a).neg (numeratorOf a).pos := h.andE₂
  have e := ZT.toZ_eq x.rep.andE₁
  simp only [x, traceRep, Rep.plus, Rep.minus, Rep.bar, Rep.raw, ZT.toZ_mul, ZT.toZ_ofNat, re_add,
    re_neg, re_scale, re_conjugate, raw_real, Q.mk_mul, map_mul] at e
  simp only [ZT.toZ] at e
  apply Common.mul_cancel_le
    (positive_product _ _ (positive_product _ _ Common.one_le_two hD) hB)
  ipra_le (𝔞 (rawDen w)*𝔞 (rawDen w))*sl sgn with e

/-! ## The sum of the two exponents -/

variable (Γ) in
/-- The numerator `G` of `-(h + h̄ + ρ)` over `F·X·d·D²`. -/
def orderGap (p l d X w A F : PTm n) : Groth (Q Γ) :=
  let r : Groth (Q Γ) := 𝔞 (rePos w)-𝔞 (reNeg w)
  2*r*𝔞 A*𝔞 d*𝔞 (rawDen w)+4*𝔞 F*𝔞 X*𝔞 d*𝔞 (rawDen w)^2-
    (2*r*(𝔞 p+2*𝔞 d)+(2*𝔞 p+4*𝔞 d+𝔞 l)*𝔞 (rawDen w))*(2*r)*𝔞 F*𝔞 X

/-- The exponent of the row as a represented number. -/
private def rowRep (X w A F h : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hF : Γ ⊢[PRAAx] le one F)
    (e : Γ ⊢[PRAAx] h ≐ qnegative (qmul (radiusPoint A F) (qmul (radiusPoint one X) w))) : Rep Γ :=
  (((Rep.fraction A F hF).times ((Rep.fraction one X hX).times (Rep.raw w))).minus).cast h e.eqSymm

/-- The exponent of the kernel as a represented number. -/
private def kernelRep (p l d w : PTm n) (hd : Γ ⊢[PRAAx] le one d) : Rep Γ :=
  ((((Rep.fraction (p+two*d) d hd).times (traceRep w)).plus
      (Rep.fraction (two*p+num 4*d+l) d hd)).times (traceRep w)).plus (Rep.natural (num 4)).minus

/-- **The sum of the exponent of the row and the exponent of the kernel.** -/
theorem sum_conditions (p l d X w A F h : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hX : Γ ⊢[PRAAx] le one X) (hF : Γ ⊢[PRAAx] le one F)
    (e : Γ ⊢[PRAAx] h ≐ qnegative (qmul (radiusPoint A F) (qmul (radiusPoint one X) w)))
    (order : Nonneg Γ (orderGap Γ p l d X w A F))
    (room : Nonneg Γ
      (𝔞 (circleRadius p l d)*(𝔞 F*𝔞 X*𝔞 d*𝔞 (rawDen w)^2)-orderGap Γ p l d X w A F)) :
    (Γ ⊢[PRAAx] bounded (qadd (qadd h (point h)) (realExponent p l d w)) (circleRadius p l d) one) ∧
    (Γ ⊢[PRAAx] positive (qnegative (qadd (qadd h (point h)) (realExponent p l d w)))) := by
  let D := rawDen w
  let R := circleRadius p l d
  let y : Rep Γ := rowRep X w A F h hX hF e
  let x : Rep Γ := y.plus y.bar
  let k : Rep Γ := kernelRep p l d w hd
  let z : Rep Γ := x.plus k
  let r : Groth (Q Γ) := 𝔞 (rePos w)-𝔞 (reNeg w)
  let G := orderGap Γ p l d X w A F
  -- the exponent of the row
  have yre : ZT.toZ Γ (ComplexLogarithmRemainder.re y.a) = -(𝔞 A*r) := by
    simp only [y, rowRep, Rep.cast, Rep.minus, Rep.times, Rep.fraction, Rep.raw, re_neg, re_mul,
      im_mul, radiusNumerator, eval_re_code, eval_im_code, ZT.toZ_ofNat, Q.mk_zero, map_zero,
      raw_real]
    ipra_simps
    ring
  have yE : 𝔞 y.E = 𝔞 F*(𝔞 X*𝔞 D) := by
    change 𝔞 (F*(X*D)) = _
    ipra_simps
  have xre : ZT.toZ Γ (ComplexLogarithmRemainder.re x.a) = -(2*(𝔞 A*r)*(𝔞 F*(𝔞 X*𝔞 D))) := by
    simp only [x, Rep.plus, Rep.bar, re_add, re_scale, re_conjugate, yre, yE]
    ring
  have xim : ZT.toZ Γ (ComplexLogarithmRemainder.im x.a) = 0 := by
    simp only [x, Rep.plus, Rep.bar, im_add, im_scale, im_conjugate]
    ring
  have xE : 𝔞 x.E = (𝔞 F*(𝔞 X*𝔞 D))^2 := by
    change 𝔞 (y.E*y.E) = _
    rw [Q.mk_mul, map_mul, yE]
    ring
  -- the exponent of the kernel
  have kre : ZT.toZ Γ (ComplexLogarithmRemainder.re k.a) =
      𝔞 d*𝔞 D^2*((2*r*(𝔞 p+2*𝔞 d)+(2*𝔞 p+4*𝔞 d+𝔞 l)*𝔞 D)*(2*r)-4*(𝔞 d*𝔞 D^2)) := by
    simp only [k, kernelRep, traceRep, Rep.plus, Rep.times, Rep.minus, Rep.bar, Rep.raw,
      Rep.fraction, Rep.natural, re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg,
      re_one, im_one, re_conjugate, im_conjugate, radiusNumerator, eval_re_code, eval_im_code,
      ZT.toZ_ofNat, raw_real]
    simp only [r, D]
    ipra_simps
    ring
  have kim : ZT.toZ Γ (ComplexLogarithmRemainder.im k.a) = 0 := by
    simp only [k, kernelRep, traceRep, Rep.plus, Rep.times, Rep.minus, Rep.bar, Rep.raw,
      Rep.fraction, Rep.natural, re_add, im_add, re_mul, im_mul, re_scale, im_scale, re_neg, im_neg,
      re_one, im_one, re_conjugate, im_conjugate, radiusNumerator, eval_re_code, eval_im_code,
      ZT.toZ_ofNat]
    ipra_simps
    ring
  have kE : 𝔞 k.E = (𝔞 d*𝔞 D^2)^2 := by
    change 𝔞 (((d*(D*D))*d)*(D*D)*one) = _
    ipra_simps
    ring
  -- their sum
  have zre : ZT.toZ Γ (ComplexLogarithmRemainder.re z.a) =
      -(((𝔞 d*𝔞 D^2)*(𝔞 F*(𝔞 X*𝔞 D))*𝔞 D)*G) := by
    simp only [z, Rep.plus, re_add, re_scale, xre, kre, xE, kE]
    simp only [G, orderGap, r, D]
    ring
  have zim : ZT.toZ Γ (ComplexLogarithmRemainder.im z.a) = 0 := by
    simp only [z, Rep.plus, im_add, im_scale, xim, kim]
    ring
  have zE : 𝔞 z.E =
      ((𝔞 d*𝔞 D^2)*(𝔞 F*(𝔞 X*𝔞 D))*𝔞 D)*(𝔞 F*𝔞 X*𝔞 d*𝔞 D^2) := by
    change 𝔞 (x.E*k.E) = _
    rw [Q.mk_mul, map_mul, xE, kE]
    ring
  have scale : Nonneg Γ ((𝔞 d*𝔞 D^2)*(𝔞 F*(𝔞 X*𝔞 D))*𝔞 D) := by ipra_nonneg
  have size : Nonneg Γ (𝔞 R*(𝔞 F*𝔞 X*𝔞 d*𝔞 D^2)) := by ipra_nonneg
  refine ⟨rep_bounded z R zim ?_ ?_, ?_⟩
  · exact nonneg_of_eq (z := ((𝔞 d*𝔞 D^2)*(𝔞 F*(𝔞 X*𝔞 D))*𝔞 D)*
      (𝔞 R*(𝔞 F*𝔞 X*𝔞 d*𝔞 D^2)-G)) (by rw [zre, zE]; ring) (nn_mul scale room)
  · exact nonneg_of_eq (z := ((𝔞 d*𝔞 D^2)*(𝔞 F*(𝔞 X*𝔞 D))*𝔞 D)*
      (𝔞 R*(𝔞 F*𝔞 X*𝔞 d*𝔞 D^2)+G)) (by rw [zre, zE]; ring) (nn_mul scale (nn_add size order))
  · refine rep_positive z.minus (qnegative_canonical _) ?_ ?_
    · simp only [Rep.minus, im_neg, zim, neg_zero]
    · exact nonneg_of_eq (z := ((𝔞 d*𝔞 D^2)*(𝔞 F*(𝔞 X*𝔞 D))*𝔞 D)*G)
        (by simp only [Rep.minus, re_neg, zre, neg_neg]) (nn_mul scale order)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerLeftOrder
