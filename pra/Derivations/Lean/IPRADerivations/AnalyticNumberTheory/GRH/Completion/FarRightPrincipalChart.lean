import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourRH
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The chart identities of the far-right identity at a vertex right of one

## Reference

`New/Reduction/Zeros/PrimeError.lean`, lines 322–351 and 353–393: the identities of the reference
hold for `Re s > 1` and divide by `s` and by `s − 1` (`hs_sub_ne : s − 1 ≠ 0`, and `s ≠ 0`).

## What is proved

The point is `s = a/b + i·(j − bH)/b` with `1 ≤ b < a`. Its coordinate in the Taylor chart of level
`J` is the vertex `z = centeredVertex J b H a j = s − anchor J`. The chart origin is
`r0 = WeightedContourRH.chartOrigin J = −anchor J`, so `chartPoint r0 z = z − r0`.

* `centered_vertex`: `centered J a b j (bH) ≐ centeredVertex J b H a j` (the contour coordinate and
  the vertex coordinate of the same point).
* `chart_vertex_point`: `chartPoint (chartOrigin J) (centeredVertex J b H a j) ≐ point a b j (bH)`,
  the Gaussian rational `(a + i(j − bH))/b`: the chart point of the model at a vertex is the point
  `s` itself.
* `point_lower`: `|s| ≥ 1` (from `b ≤ a`); `shifted_point_lower`: `|s − 1| ≥ 1/b` (from `b < a`).
* `chart_point_inverse` (`hs` of `FarRightPoint.far_right_point_concrete`): `s·(1/s) ≐ 1`.
* `chart_shift_inverse` (`h1`): `(s − 1)·(1/(s − 1)) ≐ 1`.
* `mellin_value`, `shifted_value`: the Mellin numerator `Z = mellinPoint a b j (bH) b` over `b²` is
  `−s`, and `(Z + b²)/b²` is `−(s − 1)`.
* `chart_atom_factor` (`hI`): `atomFactor Z b² ≐ (1/s)·(1/(s − 1))`: the Mellin point of the window
  identity and the chart point of the model are the same point.
* `pole_vertex`, `pole_chart_one`: the three forms of the chart coordinate of `s = 1` are equal:
  `centeredVertex J 1 0 1 0 ≐ PrincipalPoleContourGuards.pole J ≐ chartOne (chartOrigin J)`.
* `chart_shift`: `chartPoint (chartOrigin J) z − 1 ≐ z − pole J` for every `z`.

Not proved here: nothing is assumed beyond `1 ≤ b` and `b < a` (`b ≤ a` for `s ≠ 0`). The
conditions `2b ≤ a ≤ 3b`, `j ≤ 2bH` of the far-right identity are not needed for the chart facts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (re code scale oneCode normSq eval_re_code eval_im_code)
open GaussianGammaEulerHeadShift (shifted)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalHorner (canonical ofGaussian represents canonical_unique canonical_pair
  ofGaussian_canonical ofGaussian_represents represents_congr qadd qmul)
open GaussianRationalLowerBounds (lower lower_from_representation lower_congr
  reciprocal_identity_of_lower)
open GaussianRationalMetric (qsub qnegative qnegative_canonical qsub_represents)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical qone)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open MellinBridgePower (mellinPoint atomFactor)
open PrimeRemainderMellinEulerPower (spectralNumerator)
open PrincipalPoleContourGuards (pole)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RationalNormalForm (normalize_well_formed)
open ReferenceModelAlgebra (inverse_unique lower_negative)
open RetainedHorizontalContourGeometry (point centered point_norm_sq)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)
open WeightedContourTables (chartPoint chartOne)
open WeightedContourRH (chartOrigin chart_point_centered)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The vertex and the point -/

/-- The contour coordinate `centered J a b j (bH)` is the vertex `centeredVertex J b H a j`. -/
theorem centered_vertex (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] centered J a b j (b*H) ≐ centeredVertex J b H a j :=
  canonical_unique _ _ (vertexNumerator J b H a j) b
    (show Γ ⊢[PRAAx] canonical (centered J a b j (b*H)) from
      ofGaussian_canonical (vertexNumerator J b H a j) b hb)
    (canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb)) hb
    (show Γ ⊢[PRAAx] represents (centered J a b j (b*H)) (vertexNumerator J b H a j) b from
      ofGaussian_represents (vertexNumerator J b H a j) b hb)
    (centered_vertex_represents J b H a j hb)

/-- **The chart point at a vertex is the point itself**: `z − r0 = (a + i(j − bH))/b`. -/
theorem chart_vertex_point (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] chartPoint (chartOrigin J) (centeredVertex J b H a j) ≐ point a b j (b*H) :=
  (show Γ ⊢[PRAAx] chartPoint (chartOrigin J) (centeredVertex J b H a j) ≐
      chartPoint (chartOrigin J) (centered J a b j (b*H)) from
    qsub_congr (centered_vertex J a b j H hb).eqSymm (.eqRefl _)).eqTrans
    (chart_point_centered J a b j (b*H) hb)

/-! ### Lower bounds -/

/-- `|s| ≥ 1` for `s = (a + i(j − K))/b` with `b ≤ a`. -/
theorem point_lower (a b j K : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hba : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] lower (point a b j K) one one := by
  have h : Γ ⊢[PRAAx] le (b*b) (normSq (code (ZT.ofNat a) (⟨j,K⟩ : ZT n))) :=
    le_congr (.eqRefl _) (point_norm_sq a j K).eqSymm
      (le_trans (le_trans (mul_le_mul_left b hba) (mul_le_mul_right a hba))
        (le_add_right (a*a) (ad j K*ad j K)))
  exact lower_from_representation (point a b j K) (code (ZT.ofNat a) (⟨j,K⟩ : ZT n)) b one one hb
    (le_refl one) (ofGaussian_represents _ b hb) (le_congr (by ipra_ring) (by ipra_ring) h)

/-- The real part of the numerator of `s − 1` over `b`. -/
theorem re_shifted_numerator (a b j K : PTm n) :
    ZT.toZ Γ (re (GaussianRootAlgebra.sub (code (ZT.ofNat a) (⟨j,K⟩ : ZT n)) (scale b oneCode))) =
      𝔞 a-𝔞 b := by
  simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one,
    eval_re_code, ZT.toZ_ofNat]
  ipra_lc

/-- `|s − 1| ≥ 1/b` for `s = (a + i(j − K))/b` with `b < a`. -/
theorem shifted_point_lower (a b j K : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) : Γ ⊢[PRAAx] lower (qsub (point a b j K) qone) one b := by
  have rep : Γ ⊢[PRAAx] represents (qsub (point a b j K) qone)
      (GaussianRootAlgebra.sub (code (ZT.ofNat a) (⟨j,K⟩ : ZT n)) (scale b oneCode)) b :=
    qsub_represents _ _ (code (ZT.ofNat a) (⟨j,K⟩ : ZT n)) (scale b oneCode) b hb
      (ofGaussian_represents _ b hb) (GaussianRationalReciprocal.qone_represents_scaled b)
  have hpos : Γ ⊢[PRAAx] le one
      (normSq (GaussianRootAlgebra.sub (code (ZT.ofNat a) (⟨j,K⟩ : ZT n)) (scale b oneCode))) := by
    refine le_trans (Common.one_le_mul _ _ (Common.one_le_succ (monus a (succ b)))
      (Common.one_le_succ (monus a (succ b))))
      (DecayGridPoint.sq_le_normSq _ (succ (monus a (succ b))) ?_)
    have ea := natEq (eq_add_of_le ha)
    rw [re_shifted_numerator]
    ipra_lc (𝔞 a-𝔞 b+1+𝔞 (monus a (succ b)))*ea
  exact lower_from_representation _ _ b one b hb hb rep
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (b*b) hpos))

/-! ### The two reciprocal identities -/

/-- **`s·(1/s) ≐ 1` at a vertex** (`hs` of `far_right_point_concrete`). -/
theorem chart_point_inverse (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hba : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] qmul (chartPoint (chartOrigin J) (centeredVertex J b H a j))
      (reciprocal (chartPoint (chartOrigin J) (centeredVertex J b H a j))) ≐ qone :=
  reciprocal_identity_of_lower _ one one (le_refl one) (le_refl one)
    (lower_congr (chart_vertex_point J a b j H hb).eqSymm (.eqRefl _) (.eqRefl _)
      (point_lower a b j (b*H) hb hba))

/-- **`(s − 1)·(1/(s − 1)) ≐ 1` at a vertex right of one** (`h1` of `far_right_point_concrete`). -/
theorem chart_shift_inverse (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] qmul (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone)
      (reciprocal (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone)) ≐ qone :=
  reciprocal_identity_of_lower _ one b (le_refl one) hb
    (lower_congr (qsub_congr (chart_vertex_point J a b j H hb).eqSymm (.eqRefl _)) (.eqRefl _)
      (.eqRefl _) (shifted_point_lower a b j (b*H) hb ha))

/-! ### The Mellin point -/

/-- The Mellin numerator over `b²` is `−s`. -/
theorem mellin_value (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ofGaussian (mellinPoint a b j (b*H) b) (b*b) ≐ qnegative (point a b j (b*H)) := by
  ipra_gauss_eq with [hb, Common.one_le_mul b b hb hb]
    using [mellinPoint, spectralNumerator, point, GaussianDominantPairAlgebra.radiusNumerator,
      ComplexPhase.numerator]

/-- The shifted Mellin numerator over `b²` is `−(s − 1)`. -/
theorem shifted_value (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] ofGaussian (shifted (mellinPoint a b j (b*H) b) (b*b)) (b*b) ≐
      qnegative (qsub (point a b j (b*H)) qone) := by
  ipra_gauss_eq with [hb, Common.one_le_mul b b hb hb]
    using [shifted, GaussianGammaEulerHeadLower.translated, mellinPoint, spectralNumerator, point,
      GaussianDominantPairAlgebra.radiusNumerator, ComplexPhase.numerator]

/-- `(−u)·(−v) ≐ u·v`. -/
theorem negative_times_negative (u v : PTm n) :
    Γ ⊢[PRAAx] qmul (qnegative u) (qnegative v) ≐ qmul u v := by
  ipra_gauss_eq

/-- If `x ≐ −y` and both have their reciprocals as inverses, then `1/x ≐ −(1/y)`. -/
theorem negative_reciprocal (x y : PTm n) (hx : Γ ⊢[PRAAx] x ≐ qnegative y)
    (hX : Γ ⊢[PRAAx] qmul x (reciprocal x) ≐ qone)
    (hY : Γ ⊢[PRAAx] qmul y (reciprocal y) ≐ qone) :
    Γ ⊢[PRAAx] reciprocal x ≐ qnegative (reciprocal y) :=
  inverse_unique x _ _ (reciprocal_canonical x) (qnegative_canonical _) hX
    ((qmul_congr hx (.eqRefl _)).eqTrans ((negative_times_negative y (reciprocal y)).eqTrans hY))

/-- **The atom factor of the Mellin point is `(1/s)·(1/(s − 1))` at the chart point** (`hI` of
`far_right_point_concrete`). -/
theorem chart_atom_factor (J a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] atomFactor (mellinPoint a b j (b*H) b) (b*b) ≐
      qmul (reciprocal (chartPoint (chartOrigin J) (centeredVertex J b H a j)))
        (reciprocal (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone)) := by
  have hba : Γ ⊢[PRAAx] le b a := le_of_lt ha
  have es := chart_vertex_point (Γ := Γ) J a b j H hb
  have e0 : Γ ⊢[PRAAx] ofGaussian (mellinPoint a b j (b*H) b) (b*b) ≐
      qnegative (chartPoint (chartOrigin J) (centeredVertex J b H a j)) :=
    (mellin_value a b j H hb).eqTrans (negative_congr es.eqSymm)
  have e1 : Γ ⊢[PRAAx] ofGaussian (shifted (mellinPoint a b j (b*H) b) (b*b)) (b*b) ≐
      qnegative (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone) :=
    (shifted_value a b j H hb).eqTrans (negative_congr (qsub_congr es.eqSymm (.eqRefl _)))
  have l0 : Γ ⊢[PRAAx] lower (ofGaussian (mellinPoint a b j (b*H) b) (b*b)) one one :=
    lower_congr (mellin_value a b j H hb).eqSymm (.eqRefl _) (.eqRefl _)
      (lower_negative _ _ _ (point_lower a b j (b*H) hb hba))
  have l1 : Γ ⊢[PRAAx] lower (ofGaussian (shifted (mellinPoint a b j (b*H) b) (b*b)) (b*b))
      one b :=
    lower_congr (shifted_value a b j H hb).eqSymm (.eqRefl _) (.eqRefl _)
      (lower_negative _ _ _ (shifted_point_lower a b j (b*H) hb ha))
  have r0 := negative_reciprocal _ _ e0
    (reciprocal_identity_of_lower _ one one (le_refl one) (le_refl one) l0)
    (chart_point_inverse J a b j H hb hba)
  have r1 := negative_reciprocal _ _ e1
    (reciprocal_identity_of_lower _ one b (le_refl one) hb l1)
    (chart_shift_inverse J a b j H hb ha)
  exact (show Γ ⊢[PRAAx] atomFactor (mellinPoint a b j (b*H) b) (b*b) ≐
      qmul (qnegative (reciprocal (chartPoint (chartOrigin J) (centeredVertex J b H a j))))
        (qnegative (reciprocal (qsub (chartPoint (chartOrigin J) (centeredVertex J b H a j)) qone)))
    from qmul_congr r0 r1).eqTrans (negative_times_negative _ _)

/-! ### The coordinate of `s = 1` -/

/-- The vertex form of the pole coordinate is `PrincipalPoleContourGuards.pole J`. -/
theorem pole_vertex (J : PTm n) : Γ ⊢[PRAAx] centeredVertex J one zero one zero ≐ pole J := by
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (vertexNumerator J one zero one zero)
      (code (⟨one,one*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)) := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [vertexNumerator, eval_re_code]
    · simp only [vertexNumerator, eval_im_code]
      simp only [ZT.toZ]
      ipra_lc
  exact canonical_unique _ _ (code (⟨one,one*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)) one
    (canonical_pair _ _ (normalize_well_formed _ _ (le_refl one))
      (normalize_well_formed _ _ (le_refl one)))
    (PrincipalPoleContourGuards.pole_canonical J) (le_refl one)
    (represents_congr (.eqRefl _) he (.eqRefl _)
      (centered_vertex_represents J one zero one zero (le_refl one)))
    (PrincipalPoleContourGuards.pole_represents J)

/-- The chart form `r0 + 1` of the pole coordinate is `PrincipalPoleContourGuards.pole J`. -/
theorem pole_chart_one (J : PTm n) : Γ ⊢[PRAAx] chartOne (chartOrigin J) ≐ pole J := by
  ipra_gauss_eq using [chartOne, chartOrigin, pole, centered]

/-- `(z − r) − 1 ≐ z − (r + 1)`. -/
theorem sub_sub_one (z r : PTm n) : Γ ⊢[PRAAx] qsub (qsub z r) qone ≐ qsub z (qadd r qone) := by
  ipra_gauss_eq

/-- **`s − 1` in the chart**: `chartPoint (chartOrigin J) z − 1 ≐ z − pole J`. -/
theorem chart_shift (J z : PTm n) :
    Γ ⊢[PRAAx] qsub (chartPoint (chartOrigin J) z) qone ≐ qsub z (pole J) :=
  (show Γ ⊢[PRAAx] qsub (chartPoint (chartOrigin J) z) qone ≐ qsub z (chartOne (chartOrigin J)) from
    sub_sub_one z (chartOrigin J)).eqTrans (qsub_congr (.eqRefl z) (pole_chart_one J))

#print axioms chart_vertex_point
#print axioms chart_point_inverse
#print axioms chart_shift_inverse
#print axioms chart_atom_factor
#print axioms pole_vertex
#print axioms chart_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalChart
