import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerKernelCircle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerContourFunction

/-!
# The two halves of the unit circle and the real part of the displacement from the pole

For a Gaussian rational `w` let `s = w + w̄` (twice the real part of `w`).

* `trace_axis`: `s` lies on the real axis.
* `half_circle_cases`: `s` is nonnegative or `-s` is nonnegative. These are the hypotheses
  `right` and `left` of `PrimeWindowTowerKernelCircle.right_half` and `.left_half`.
* `displacement_real_part`: for the point `z = circlePoint J X w = c + w/X` of the circle about
  the pole `c = centeredVertex J one zero one zero`,

      (z - c) + conj(z - c) = (1/X)·s,

  that is, `Re(z - c) = Re w / X`.
* `kernel_circle_cases`: the disjunction of the two hypotheses together with `w·w̄ = 1` for a
  point of squared absolute value `1`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelCircleHalves

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add eval_im_code eval_re_code)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveRealArithmetic (positive sign)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalHorner (canonical_unique qadd qadd_canonical qadd_represents qmul
  qmul_canonical represents_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalReciprocal (conjugate im_conjugate re_conjugate)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel)
open GaussianRootAlgebra (equal_of_values im_add im_mul im_scale re_add re_mul re_scale)
open RationalGaussianEmbedding (axis axis_congr axis_negative embed embed_axis embed_canonical
  embed_from_representation native)
open RationalSupMetric (denominatorOf numeratorOf)
open PrimeWindowTowerContourFunction (circlePoint)
open PrimeWindowTowerKernelCircleAlgebra (Rep)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- **The sum of a Gaussian rational and its conjugate is real.** -/
theorem trace_axis (w : PTm n) : Γ ⊢[PRAAx] axis (qadd w (point w)) :=
  let a := rawGaussian w
  let E := rawDen w
  have hE := raw_den_positive (Γ := Γ) w
  let r := RationalIntegerNormalization.normalize (ComplexLogarithmRemainder.re (add a (conjugate a))) E
  axis_congr
    (canonical_unique _ _ _ _ (qadd_canonical _ _) (embed_canonical r) hE
      (represents_congr (.eqRefl _) (hAB := .eqRefl _)
        (h := qadd_represents w (point w) a (conjugate a) E hE (raw_represents w)
          (point_represents w a E hE (raw_represents w)))
        (by
          apply equal_of_values <;>
            simp only [re_add, im_add, re_conjugate, im_conjugate, native, eval_re_code,
              eval_im_code, ZT.toZ_ofNat] <;>
            ipra_simps <;> ring))
      (hrv := embed_from_representation (Γ := Γ) r _ E
        (RationalIntegerNormalization.normalize_preserves_value
          (ComplexLogarithmRemainder.re (add a (conjugate a))) E hE))).eqSymm
    (embed_axis r)

/-- A rational code whose numerator is not positive has a nonnegative negative. -/
theorem negative_sign (a : PTm n)
    (h : Γ ⊢[PRAAx] le (numeratorOf a).pos (numeratorOf a).neg) :
    Γ ⊢[PRAAx] sign (RationalArithmetic.negative a) :=
  GaussianRationalL1.nonnegative_of_representation _
    (monus (numeratorOf a).neg (numeratorOf a).pos) (denominatorOf a)
    (RationalArgmin.denominator_positive a)
    (GaussianRationalHorner.scalar_congr (.eqRefl _)
      (by apply ZT.derive; simp only [ZT.toZ_neg, ZT.toZ_ofNat]; ipra_lc [ZT.toZ] (natEq (eq_add_of_le h)))
      (.eqRefl _) (RationalRepresentations.represents_negative a (numeratorOf a) (denominatorOf a)
        (RationalRepresentations.represents_self a)))

/-- **The two halves.** `w + w̄` is nonnegative or its negative is nonnegative. -/
theorem half_circle_cases (w : PTm n) :
    Γ ⊢[PRAAx] positive (qadd w (point w)) ⋎ positive (qnegative (qadd w (point w))) :=
  let s := qadd w (point w)
  have ax := trace_axis (Γ := Γ) w
  .orE (le_total (numeratorOf (fstT s)).neg (numeratorOf (fstT s)).pos)
    (.orI₁ (.andI ax.wk Prf.hyp0))
    (.orI₂ (.andI (axis_negative s ax.wk)
      (GaussianPositiveRealArithmetic.sign_congr (fst_pair _ _).eqSymm
        (negative_sign (fstT s) Prf.hyp0))))

/-- **The real part of the displacement from the pole.** For `z = c + w/X`:
`(z - c) + conj(z - c) = (1/X)·(w + w̄)`. -/
theorem displacement_real_part (J X w : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx]
      qadd (qsub (circlePoint J X w) (centeredVertex J one zero one zero))
        (point (qsub (circlePoint J X w) (centeredVertex J one zero one zero))) ≐
      qmul (radiusPoint one X) (qadd w (point w)) :=
  let T : Rep Γ := (Rep.fraction one X hX).times (Rep.raw w)
  have step := qadd_sub_cancel (Γ := Γ) (centeredVertex J one zero one zero)
    (qmul (radiusPoint one X) w) (qmul_canonical _ _)
  (qadd_congr step (GaussianRationalConjugation.point_congr step)).eqTrans
    (Rep.equal (T.plus T.bar) ((Rep.fraction one X hX).times ((Rep.raw w).plus (Rep.raw w).bar))
      (qadd_canonical _ _) (qmul_canonical _ _) (by
        apply equal_of_values <;>
          simp only [T, Rep.raw, Rep.times, Rep.plus, Rep.bar, Rep.fraction, re_add, im_add,
            re_mul, im_mul, re_scale, im_scale, re_conjugate, im_conjugate,
            GaussianDominantPairAlgebra.radiusNumerator, eval_re_code, eval_im_code,
            ZT.toZ_ofNat] <;>
          ipra_simps <;> ring))

/-- **The hypotheses of the two bounds at a point of the unit circle.** -/
theorem kernel_circle_cases (w : PTm n)
    (hu : Γ ⊢[PRAAx] GaussianRationalMetric.qnormSq w ≐
      GaussianEuclideanDistanceName.fraction one one) :
    Γ ⊢[PRAAx]
      (qmul w (point w) ≐ GaussianRationalReciprocal.qone) ⋏
        (positive (qadd w (point w)) ⋎ positive (qnegative (qadd w (point w)))) :=
  .andI (PrimeWindowTowerKernelCircle.unit_product w hu) (half_circle_cases w)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerKernelCircleHalves
