import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircleHalves
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalColumn

/-!
# A vertex of a mesh next to a point of the circle of Newman's method

Let `w` be a Gaussian rational of absolute value `1` with the raw numerator
`rawGaussian w = (rePos - reNeg) + i·(imPos - imNeg)` over the denominator `rawDen w`, let `X ≥ 1`
be the inverse radius of the circle and `z = circlePoint J X w = c + w/X`, where
`c = centeredVertex J one zero one zero` is the pole. For a mesh denominator `b ≥ 1` and a height
`H ≥ 1` put `E = X·rawDen w` and

    realIndex X b w   = ⌊b·(1 + Re w/X)⌋ + 1 = ⌊(b·E + b·rePos - b·reNeg)/E⌋ + 1,
    imagIndex X b H w = ⌊b·(H + Im w/X)⌋     = ⌊(b·H·E + b·imPos - b·imNeg)/E⌋,

and `roundedVertex J X b H w = centeredVertex J b H (realIndex X b w) (imagIndex X b H w)`. The
real part of the vertex exceeds that of `z` by a positive amount of at most `1/b`, and the
imaginary part of `z` exceeds that of the vertex by less than `1/b`.

* `re_lower`, `re_upper`, `im_lower`, `im_upper`: the coordinates of `w` are at most `1` in
  absolute value, as inequalities between the numerators.
* `rounded_vertex_near`: `|roundedVertex - z| ≤ 2/b`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferRounding

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad ad_sq)
open ComplexLogarithmRemainder (eval_im_code eval_re_code normSq normSq_eval)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint)
open GaussianRationalHorner (positive_product qadd qmul represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_of_cleared bounded_to_cleared distanceBounded qsub)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRootAlgebra (im_add im_mul im_neg im_scale re_add re_mul re_neg re_scale)
open PrimeRemainderCauchyScaledCircle (unitCircle)
open PrimeWindowTowerContourFunction (circlePoint)
open PrimeWindowTowerKernelCircleAlgebra (Rep)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## A coordinate of a Gaussian integer of bounded norm -/

/-- If `(p - q)² + s ≤ d²` then `q ≤ p + d`. -/
theorem coordinate_lower (p q s d : PTm n)
    (h : Γ ⊢[PRAAx] le (ad p q*ad p q+s) (d*d)) : Γ ⊢[PRAAx] le q (p+d) := by
  refine .orE (lt_or_le (p+d) q) ?_ Prf.hyp0
  let Δ := lt (p+d) q :: Γ
  have c : Δ ⊢[PRAAx] le (succ (p+d)) q := Prf.hyp0
  have big : Δ ⊢[PRAAx] le (succ (d*d)) (ad p q*ad p q+s) := by
    ipra_le sl c ^ 2 + 2 * sl c * (𝔞 d + 1) + 2 * 𝔞 d + 𝔞 s with natEq (ad_sq (Γ := Δ) p q)
  exact le_lt_absurd _ h.wk big

/-- If `(p - q)² + s ≤ d²` then `p ≤ q + d`. -/
theorem coordinate_upper (p q s d : PTm n)
    (h : Γ ⊢[PRAAx] le (ad p q*ad p q+s) (d*d)) : Γ ⊢[PRAAx] le p (q+d) := by
  refine .orE (lt_or_le (q+d) p) ?_ Prf.hyp0
  let Δ := lt (q+d) p :: Γ
  have c : Δ ⊢[PRAAx] le (succ (q+d)) p := Prf.hyp0
  have big : Δ ⊢[PRAAx] le (succ (d*d)) (ad p q*ad p q+s) := by
    ipra_le sl c ^ 2 + 2 * sl c * (𝔞 d + 1) + 2 * 𝔞 d + 𝔞 s with natEq (ad_sq (Γ := Δ) p q)
  exact le_lt_absurd _ h.wk big

/-! ## The numerators of a point of the unit circle -/

/-- The positive part of the numerator of the real part of `w` over `rawDen w`. -/
def rePos (w : PTm n) : PTm n := fstT (fstT (rawGaussian w))

/-- The negative part of the numerator of the real part of `w` over `rawDen w`. -/
def reNeg (w : PTm n) : PTm n := sndT (fstT (rawGaussian w))

/-- The positive part of the numerator of the imaginary part of `w` over `rawDen w`. -/
def imPos (w : PTm n) : PTm n := fstT (sndT (rawGaussian w))

/-- The negative part of the numerator of the imaginary part of `w` over `rawDen w`. -/
def imNeg (w : PTm n) : PTm n := sndT (sndT (rawGaussian w))

/-- The raw numerator of a point of the unit circle has norm at most the denominator. -/
theorem unit_norm (w : PTm n) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (ad (rePos w) (reNeg w)*ad (rePos w) (reNeg w)+
      ad (imPos w) (imNeg w)*ad (imPos w) (imNeg w)) (rawDen w*rawDen w) := by
  have h : Γ ⊢[PRAAx] le (normSq (rawGaussian w)) (rawDen w*rawDen w) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (bounded_to_cleared w (rawGaussian w) (rawDen w) one one (raw_den_positive w) (le_refl one)
        (raw_represents w) (unit_bounded w hu))
  exact h

theorem re_lower (w : PTm n) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (reNeg w) (rePos w+rawDen w) :=
  coordinate_lower _ _ _ _ (unit_norm w hu)

theorem re_upper (w : PTm n) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (rePos w) (reNeg w+rawDen w) :=
  coordinate_upper _ _ _ _ (unit_norm w hu)

theorem im_lower (w : PTm n) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (imNeg w) (imPos w+rawDen w) :=
  coordinate_lower _ _ _ _ (le_congr (add_comm _ _) (.eqRefl _) (unit_norm w hu))

theorem im_upper (w : PTm n) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] le (imPos w) (imNeg w+rawDen w) :=
  coordinate_upper _ _ _ _ (le_congr (add_comm _ _) (.eqRefl _) (unit_norm w hu))

/-! ## The rounded vertex -/

/-- The denominator `E = X·rawDen w` of `w/X`. -/
def circleDen (X w : PTm n) : PTm n := X*rawDen w

/-- The numerator `b·E + b·rePos - b·reNeg` of `b·(1 + Re w/X)` over `E`. -/
def realNumerator (X b w : PTm n) : PTm n :=
  monus (b*circleDen X w+b*rePos w) (b*reNeg w)

/-- The index `⌊b·(1 + Re w/X)⌋ + 1` of the real part. -/
def realIndex (X b w : PTm n) : PTm n := succ (quo (realNumerator X b w) (circleDen X w))

/-- The numerator `b·H·E + b·imPos - b·imNeg` of `b·(H + Im w/X)` over `E`. -/
def imagNumerator (X b H w : PTm n) : PTm n :=
  monus ((b*H)*circleDen X w+b*imPos w) (b*imNeg w)

/-- The index `⌊b·(H + Im w/X)⌋` of the imaginary part. -/
def imagIndex (X b H w : PTm n) : PTm n := quo (imagNumerator X b H w) (circleDen X w)

/-- The vertex of the mesh `1/b` next to `c + w/X`. -/
def roundedVertex (J X b H w : PTm n) : PTm n :=
  centeredVertex J b H (realIndex X b w) (imagIndex X b H w)

theorem circle_den_positive (X w : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le one (circleDen X w) :=
  positive_product _ _ hX (raw_den_positive w)

/-- `rawDen w ≤ X·rawDen w`. -/
theorem den_le_circle (X w : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le (rawDen w) (circleDen X w) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (rawDen w) hX)

/-- The numerator of the real index without truncated subtraction. -/
theorem real_numerator_eq (X b w : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] b*circleDen X w+b*rePos w ≐ b*reNeg w+realNumerator X b w := by
  have low : Γ ⊢[PRAAx] le (reNeg w) (circleDen X w+rePos w) :=
    le_trans (re_lower w hu)
      (le_congr (add_comm _ _) (.eqRefl _) (add_le_add_right (rePos w) (den_le_circle X w hX)))
  exact eq_add_of_le (le_congr (.eqRefl _) (mul_add _ _ _) (mul_le_mul_left b low))

/-- The numerator of the imaginary index without truncated subtraction. -/
theorem imag_numerator_eq (X b H w : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hH : Γ ⊢[PRAAx] le one H) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] (b*H)*circleDen X w+b*imPos w ≐ b*imNeg w+imagNumerator X b H w := by
  have wide : Γ ⊢[PRAAx] le (circleDen X w) (H*circleDen X w) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (circleDen X w) hH)
  have low : Γ ⊢[PRAAx] le (imNeg w) (H*circleDen X w+imPos w) :=
    le_trans (im_lower w hu)
      (le_congr (add_comm _ _) (.eqRefl _)
        (add_le_add_right (imPos w) (le_trans (den_le_circle X w hX) wide)))
  exact eq_add_of_le (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left b low))

/-- The remainder of the division that defines the real index. -/
def realRemainder (X b w : PTm n) : PTm n := rem (realNumerator X b w) (circleDen X w)

/-- The remainder of the division that defines the imaginary index. -/
def imagRemainder (X b H w : PTm n) : PTm n := rem (imagNumerator X b H w) (circleDen X w)

/-- The division that defines the real index. -/
theorem real_division (X b w : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] (realNumerator X b w+circleDen X w ≐
        circleDen X w*realIndex X b w+realRemainder X b w) ⋏
      le (succ (realRemainder X b w)) (circleDen X w) := by
  have d := div_mod_at (x := realNumerator X b w)
    (Common.pos_of_one_le (circle_den_positive X w hX))
  exact .andI ((congrAdd d.andE₁ (.eqRefl _)).eqTrans (by unfold realIndex realRemainder; ipra_ring))
    d.andE₂

/-- The division that defines the imaginary index. -/
theorem imag_division (X b H w : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] (imagNumerator X b H w ≐
        circleDen X w*imagIndex X b H w+imagRemainder X b H w) ⋏
      le (succ (imagRemainder X b H w)) (circleDen X w) :=
  div_mod_at (x := imagNumerator X b H w) (Common.pos_of_one_le (circle_den_positive X w hX))

/-- **The rounded vertex is within `2/b` of the point of the circle.** -/
theorem rounded_vertex_near (J X b H w : PTm n) (hX : Γ ⊢[PRAAx] le one X)
    (hb : Γ ⊢[PRAAx] le one b) (hH : Γ ⊢[PRAAx] le one H) (hu : Γ ⊢[PRAAx] unitCircle w) :
    Γ ⊢[PRAAx] distanceBounded (roundedVertex J X b H w) (circlePoint J X w) two b := by
  have da := real_division (Γ := Γ) X b w hX
  have dj := imag_division (Γ := Γ) X b H w hX
  have la := da.andE₂
  have lj := dj.andE₂
  let Zp : Rep Γ := ⟨roundedVertex J X b H w,
    vertexNumerator J b H (realIndex X b w) (imagIndex X b H w), b, hb,
    centered_vertex_represents J b H (realIndex X b w) (imagIndex X b H w) hb⟩
  let Cc : Rep Γ := ⟨centeredVertex J one zero one zero, vertexNumerator J one zero one zero, one,
    le_refl one, centered_vertex_represents J one zero one zero (le_refl one)⟩
  let Zr : Rep Γ := Cc.plus ((Rep.fraction one X hX).times (Rep.raw w))
  let Df : Rep Γ := Zp.plus Zr.minus
  have e₁ := natEq (real_numerator_eq X b w hX hu)
  have e₂ := natEq da.andE₁
  have e₃ := natEq (imag_numerator_eq X b H w hX hH hu)
  have e₄ := natEq dj.andE₁
  have hre : ZT.toZ Γ (ComplexLogarithmRemainder.re Df.a) =
      𝔞 (circleDen X w) - 𝔞 (realRemainder X b w) := by
    simp only [Df, Zp, Zr, Cc, Rep.plus, Rep.minus, Rep.times, Rep.fraction, Rep.raw, re_add,
      re_scale, re_neg, re_mul, im_mul, vertexNumerator, radiusNumerator, eval_re_code,
      eval_im_code, ZT.toZ_ofNat]
    simp only [ZT.toZ, ComplexLogarithmRemainder.re, ComplexLogarithmRemainder.im, rePos, reNeg,
      imPos, imNeg, circleDen] at e₁ e₂ ⊢
    ipra_simps
    linear_combination -e₂ - e₁
  have him : ZT.toZ Γ (ComplexLogarithmRemainder.im Df.a) = -𝔞 (imagRemainder X b H w) := by
    simp only [Df, Zp, Zr, Cc, Rep.plus, Rep.minus, Rep.times, Rep.fraction, Rep.raw, im_add,
      im_scale, im_neg, re_mul, im_mul, vertexNumerator, radiusNumerator, eval_re_code,
      eval_im_code, ZT.toZ_ofNat]
    simp only [ZT.toZ, ComplexLogarithmRemainder.re, ComplexLogarithmRemainder.im, rePos, reNeg,
      imPos, imNeg, circleDen] at e₃ e₄ ⊢
    ipra_simps
    linear_combination -e₄ - e₃
  have hn : Groth.ι (Q.mk Γ (normSq Df.a)) =
      (Groth.ι (Q.mk Γ (circleDen X w)) - Groth.ι (Q.mk Γ (realRemainder X b w))) ^ 2 +
        (Groth.ι (Q.mk Γ (imagRemainder X b H w))) ^ 2 := by
    rw [normSq_eval, hre, him]
    ring
  have hEq : Groth.ι (Q.mk Γ (circleDen X w)) =
      Groth.ι (Q.mk Γ X) * Groth.ι (Q.mk Γ (rawDen w)) := by
    simp only [circleDen]
    ipra_simps
  refine bounded_of_cleared _ Df.a Df.E two b Df.pos hb Df.rep ?_
  change Γ ⊢[PRAAx] le ((b*b)*normSq Df.a)
    ((two*two)*((b*(one*(X*rawDen w)))*(b*(one*(X*rawDen w)))))
  ipra_le 𝔞 b ^ 2 * (2 * 𝔞 (circleDen X w) ^ 2 +
      𝔞 (realRemainder X b w) * (𝔞 (circleDen X w) + (sl la + 1)) +
      (sl lj + 1) * (𝔞 (circleDen X w) + 𝔞 (imagRemainder X b H w)))
    using (rw [hn, hEq]; ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferRounding
