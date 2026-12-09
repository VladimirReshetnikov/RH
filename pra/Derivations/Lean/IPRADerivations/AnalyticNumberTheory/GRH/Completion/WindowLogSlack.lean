import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpLog

/-!
# Real slacks: from absolute errors and a lower bound to a relative comparison

Notation as in `KernelNodesWeighted`: `relative a b w ε` is `|a - b| ≤ ε w` on the real axis (both
slacks `b + ε w - a`, `a + ε w - b` are nonnegative reals). Write `e_s = 1/2^s`
(`radiusPoint one (unit s)`), `A/B = radiusPoint A B`.

Proved here, as object derivations for free terms:

* `slack_radius`: a nonnegative canonical real `T` with `|T| ≤ A/B` satisfies `A/B - T ≥ 0`
  (the generalisation of `NodeArgumentsSlack.slack_of_bounded` from `1/L` to `A/B`);
* `two_sided`: if `a - b` is real and `|a - b| ≤ A/B`, then `A/B - (a - b) ≥ 0` and
  `A/B - (b - a) ≥ 0` (split on the sign of `a - b`);
* `relative_of_absolute`: `w ≥ 0`, `w - 1/Θ ≥ 0`, `a - wZ` real and `|a - wZ| ≤ 1/(2^s Θ)` give
  `relative a (wZ) w e_s` (the absolute error is paid by the lower bound of the weight);
* `lower_of_product`: `w ≥ 0`, `Z` real with `|Z| ≤ B`, `|w₀ - wZ| ≤ 1/4`, `|w₀ - 1| ≤ 1/4`
  (both differences real) give `w - 1/(2B) ≥ 0`.

The two identities behind the last two items are checked on common representations
(`relative_identities`, `lower_identity`).

Not proved here: nothing beyond the displayed hypotheses of each theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogSlack

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive sign positive_congr sign_congr positive_add positive_multiply
  positive_from_representation natural_representation)
open GaussianRationalHorner (qzero qadd qmul canonical represents qadd_represents qmul_represents qadd_canonical
  qmul_canonical canonical_unique represents_congr represents_rescale positive_product ofGaussian_canonical
  zero_represents ofGaussian_represents)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical qsub_represents
  bounded_to_cleared)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (rescale_to qadd_congr qsub_congr qmul_congr qone)
open GaussianRationalDistanceOrder (reversed_difference distance_symmetric)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_mul im_mul re_scale im_scale re_neg
  im_neg re_one im_one)
open RationalGaussianEmbedding (axis native axis_negative axis_congr)
open KernelNodesWeighted (relative sign_negative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### One-sided and two-sided slacks of a norm bound -/

/-- `T ≥ 0` and `|T| ≤ A/B` give `A/B - T ≥ 0`. -/
theorem slack_radius (T A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] canonical T)
    (hT : Γ ⊢[PRAAx] positive T) (hb : Γ ⊢[PRAAx] bounded T A B) :
    Γ ⊢[PRAAx] positive (qsub (radiusPoint A B) T) := by
  let r := fstT T
  let N := GaussianPositiveRealArithmetic.numerator r
  let D := denominatorOf r
  have hD : Γ ⊢[PRAAx] le one D := RationalArgmin.denominator_positive r
  have hr := natural_representation r hT.andE₂
  have rep : Γ ⊢[PRAAx] represents T (native (ZT.ofNat N)) D :=
    represents_congr (RationalGaussianEmbedding.canonical_axis_roundtrip T hc hT.andE₁)
      (GaussianRootAlgebra.equal_of_code (.eqRefl _)) (.eqRefl _)
      (RationalGaussianEmbedding.embed_from_representation r (ZT.ofNat N) D hr)
  have hn : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (native (ZT.ofNat N)) ≐ N*N := by
    apply deriveNat
    simp only [native, ComplexLogarithmRemainder.normSq_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  have cleared := bounded_to_cleared T _ D A B hD hB rep hb
  have sq : Γ ⊢[PRAAx] le ((B*N)*(B*N)) ((A*D)*(A*D)) :=
    le_congr ((congrMul (.eqRefl _) hn).eqTrans (by ipra_ring)) (by ipra_ring) cleared
  have hle : Γ ⊢[PRAAx] le (B*N) (A*D) := Common.le_of_sq_le sq
  have hE : Γ ⊢[PRAAx] le one (B*D) := positive_product _ _ hB hD
  have hX : Γ ⊢[PRAAx] represents (radiusPoint A B) (ComplexLogarithmRemainder.scale D (radiusNumerator A)) (B*D) :=
    represents_rescale _ _ _ _ (radius_represents A B hB)
  have hT' : Γ ⊢[PRAAx] represents T (ComplexLogarithmRemainder.scale B (native (ZT.ofNat N))) (B*D) :=
    rescale_to _ _ _ _ _ rep (mul_comm D B)
  have sub := qsub_represents _ _ _ _ _ hE hX hT'
  have e := natEq (eq_add_of_le hle)
  apply positive_from_representation _ (monus (A*D) (B*N)) (B*D) (qsub_canonical _ _) hE
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) sub
  apply equal_of_values
  · simp only [re_sub, re_scale, radiusNumerator, native, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat]
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e
    try ipra_simps
    linear_combination e
  · simp only [im_sub, im_scale, radiusNumerator, native, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring

/-- `a - b` real and `|a - b| ≤ A/B` give `A/B - (a - b) ≥ 0` and `A/B - (b - a) ≥ 0`. -/
theorem two_sided (a b A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hax : Γ ⊢[PRAAx] axis (qsub a b))
    (hd : Γ ⊢[PRAAx] distanceBounded a b A B) :
    Γ ⊢[PRAAx] positive (qsub (radiusPoint A B) (qsub a b)) ⋏ positive (qsub (radiusPoint A B) (qsub b a)) := by
  let X := qsub a b
  let Y := qsub b a
  let r := radiusPoint A B
  have hr : Γ ⊢[PRAAx] positive r := actual_positive_fraction A B hB
  have rX : Γ ⊢[PRAAx] qnegative X ≐ Y := reversed_difference a b
  have rY : Γ ⊢[PRAAx] qnegative Y ≐ X := reversed_difference b a
  refine .orE (le_total (numeratorOf (fstT X)).neg (numeratorOf (fstT X)).pos) ?_ ?_
  · have hX : (le (numeratorOf (fstT X)).neg (numeratorOf (fstT X)).pos :: Γ) ⊢[PRAAx] positive X :=
      .andI hax.wk Prf.hyp0
    exact .andI (slack_radius X A B hB.wk (qsub_canonical _ _) hX hd.wk)
      (positive_congr (qadd_congr (.eqRefl _) rY.wk.eqSymm) (positive_add _ _ hr.wk hX))
  · have axY : (le (numeratorOf (fstT X)).pos (numeratorOf (fstT X)).neg :: Γ) ⊢[PRAAx] axis Y :=
      axis_congr rX.wk (axis_negative _ hax.wk)
    have sY : (le (numeratorOf (fstT X)).pos (numeratorOf (fstT X)).neg :: Γ) ⊢[PRAAx] sign (fstT Y) :=
      sign_congr ((fst_pair _ _).eqSymm.eqTrans (congrFst rX.wk)) (sign_negative _ Prf.hyp0)
    have hY : (le (numeratorOf (fstT X)).pos (numeratorOf (fstT X)).neg :: Γ) ⊢[PRAAx] positive Y := .andI axY sY
    exact .andI (positive_congr (qadd_congr (.eqRefl _) rX.wk.eqSymm) (positive_add _ _ hr.wk hY))
      (slack_radius Y A B hB.wk (qsub_canonical _ _) hY (distance_symmetric a b A B hB hd).wk)

/-! ### From an absolute error to a relative one -/

/-- The two slack identities of `relative_of_absolute`, with `e = 1/2^s`, `ε = 1/(2^s Θ)`,
`θ = 1/Θ`, `X = a - wZ`:
`wZ + e w - a = (ε - X) + e (w - θ)` and `a + e w - wZ = (ε + X) + e (w - θ)`. -/
theorem relative_identities (a w Z s Θ : PTm n) (hΘ : Γ ⊢[PRAAx] le one Θ) :
    Γ ⊢[PRAAx] (qsub (qadd (qmul w Z) (qmul (radiusPoint one (unit s)) w)) a ≐
        qadd (qsub (radiusPoint one (unit s*Θ)) (qsub a (qmul w Z)))
          (qmul (radiusPoint one (unit s)) (qsub w (radiusPoint one Θ)))) ⋏
      (qsub (qadd a (qmul (radiusPoint one (unit s)) w)) (qmul w Z) ≐
        qadd (qsub (radiusPoint one (unit s*Θ)) (qsub (qmul w Z) a))
          (qmul (radiusPoint one (unit s)) (qsub w (radiusPoint one Θ)))) := by
  have hU := unit_positive (Γ := Γ) s
  have hUΘ := positive_product _ _ hU hΘ
  have hG : Γ ⊢[PRAAx] le one (rawDen a*rawDen w*rawDen Z) :=
    positive_product _ _ (positive_product _ _ (raw_den_positive a) (raw_den_positive w)) (raw_den_positive Z)
  have hF : Γ ⊢[PRAAx] le one (rawDen a*rawDen w*rawDen Z*(unit s*Θ)) := positive_product _ _ hG hUΘ
  have hFF := positive_product _ _ hF hF
  have ra := rescale_to a _ _ (rawDen w*rawDen Z*(unit s*Θ)) (rawDen a*rawDen w*rawDen Z*(unit s*Θ))
    (raw_represents (Γ := Γ) a) (by ipra_ring)
  have rw := rescale_to w _ _ (rawDen a*rawDen Z*(unit s*Θ)) (rawDen a*rawDen w*rawDen Z*(unit s*Θ))
    (raw_represents (Γ := Γ) w) (by ipra_ring)
  have rZ := rescale_to Z _ _ (rawDen a*rawDen w*(unit s*Θ)) (rawDen a*rawDen w*rawDen Z*(unit s*Θ))
    (raw_represents (Γ := Γ) Z) (by ipra_ring)
  have re := rescale_to _ _ _ (rawDen a*rawDen w*rawDen Z*Θ) (rawDen a*rawDen w*rawDen Z*(unit s*Θ))
    (radius_represents one (unit s) hU) (by ipra_ring)
  have rε := rescale_to _ _ _ (rawDen a*rawDen w*rawDen Z) (rawDen a*rawDen w*rawDen Z*(unit s*Θ))
    (radius_represents one (unit s*Θ) hUΘ) (by ipra_ring)
  have rθ := rescale_to _ _ _ (rawDen a*rawDen w*rawDen Z*unit s) (rawDen a*rawDen w*rawDen Z*(unit s*Θ))
    (radius_represents one Θ hΘ) (by ipra_ring)
  have ra2 := represents_rescale _ _ _ (rawDen a*rawDen w*rawDen Z*(unit s*Θ)) ra
  have rε2 := represents_rescale _ _ _ (rawDen a*rawDen w*rawDen Z*(unit s*Θ)) rε
  have rwZ := qmul_represents _ _ _ _ _ _ hF hF rw rZ
  have rew := qmul_represents _ _ _ _ _ _ hF hF re rw
  have tail := qmul_represents _ _ _ _ _ _ hF hF re (qsub_represents _ _ _ _ _ hF rw rθ)
  refine .andI ?_ ?_
  · have lhs := qsub_represents _ _ _ _ _ hFF (qadd_represents _ _ _ _ _ hFF rwZ rew) ra2
    have rhs := qadd_represents _ _ _ _ _ hFF
      (qsub_represents _ _ _ _ _ hFF rε2 (qsub_represents _ _ _ _ _ hFF ra2 rwZ)) tail
    apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qadd_canonical _ _) hFF lhs
    apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
    apply equal_of_values <;>
      simp only [re_add, im_add, re_sub, im_sub, re_mul, im_mul, re_scale, im_scale, radiusNumerator,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;>
      ipra_simps <;> ring
  · have lhs := qsub_represents _ _ _ _ _ hFF (qadd_represents _ _ _ _ _ hFF ra2 rew) rwZ
    have rhs := qadd_represents _ _ _ _ _ hFF
      (qsub_represents _ _ _ _ _ hFF rε2 (qsub_represents _ _ _ _ _ hFF rwZ ra2)) tail
    apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qadd_canonical _ _) hFF lhs
    apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
    apply equal_of_values <;>
      simp only [re_add, im_add, re_sub, im_sub, re_mul, im_mul, re_scale, im_scale, radiusNumerator,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;>
      ipra_simps <;> ring

/-- `w ≥ 0`, `w - 1/Θ ≥ 0`, `a - wZ` real and `|a - wZ| ≤ 1/(2^s Θ)` give `|a - wZ| ≤ w/2^s`
(two-sided, on the real axis). -/
theorem relative_of_absolute (a w Z s Θ : PTm n) (hΘ : Γ ⊢[PRAAx] le one Θ)
    (hlow : Γ ⊢[PRAAx] positive (qsub w (radiusPoint one Θ)))
    (hax : Γ ⊢[PRAAx] axis (qsub a (qmul w Z)))
    (hd : Γ ⊢[PRAAx] distanceBounded a (qmul w Z) one (unit s*Θ)) :
    Γ ⊢[PRAAx] relative a (qmul w Z) w (radiusPoint one (unit s)) := by
  have hUΘ := positive_product _ _ (unit_positive (Γ := Γ) s) hΘ
  have slacks := two_sided a (qmul w Z) one (unit s*Θ) hUΘ hax hd
  have tail := positive_multiply _ _ (actual_positive_fraction one (unit s) (unit_positive s)) hlow
  have ids := relative_identities a w Z s Θ hΘ
  exact .andI (positive_congr ids.andE₁.eqSymm (positive_add _ _ slacks.andE₁ tail))
    (positive_congr ids.andE₂.eqSymm (positive_add _ _ slacks.andE₂ tail))

/-! ### A lower bound for a weight from a product close to one -/

/-- `w - 1/(2B) = (1/B) (w (B - Z) + (1/4 - (w₀ - wZ)) + (1/4 - (1 - w₀)))`. -/
theorem lower_identity (w w0 Z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qsub w (radiusPoint one (two*B)) ≐
      qmul (radiusPoint one B)
        (qadd (qadd (qmul w (qsub (radiusPoint B one) Z))
            (qsub (radiusPoint one (num 4)) (qsub w0 (qmul w Z))))
          (qsub (radiusPoint one (num 4)) (qsub qone w0))) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := by ipra_le 3
  have h2B : Γ ⊢[PRAAx] le one (two*B) := positive_product _ _ Common.one_le_two hB
  have hG : Γ ⊢[PRAAx] le one (rawDen w*rawDen w0*rawDen Z) :=
    positive_product _ _ (positive_product _ _ (raw_den_positive w) (raw_den_positive w0)) (raw_den_positive Z)
  have hF : Γ ⊢[PRAAx] le one (rawDen w*rawDen w0*rawDen Z*(num 4*B)) :=
    positive_product _ _ hG (positive_product _ _ h4 hB)
  have hFF := positive_product _ _ hF hF
  have hFFF := positive_product _ _ hF hFF
  have rw := rescale_to w _ _ (rawDen w0*rawDen Z*(num 4*B)) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (raw_represents (Γ := Γ) w) (by ipra_ring)
  have r0 := rescale_to w0 _ _ (rawDen w*rawDen Z*(num 4*B)) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (raw_represents (Γ := Γ) w0) (by ipra_ring)
  have rZ := rescale_to Z _ _ (rawDen w*rawDen w0*(num 4*B)) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (raw_represents (Γ := Γ) Z) (by ipra_ring)
  have rθ := rescale_to _ _ _ (rawDen w*rawDen w0*rawDen Z*two) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (radius_represents one (two*B) h2B) (by ipra_ring)
  have rμ := rescale_to _ _ _ (rawDen w*rawDen w0*rawDen Z*num 4) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (radius_represents one B hB) (by ipra_ring)
  have rβ := rescale_to _ _ _ (rawDen w*rawDen w0*rawDen Z*(num 4*B)) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (radius_represents (Γ := Γ) B one (le_refl one)) (by ipra_ring)
  have r4 := rescale_to _ _ _ (rawDen w*rawDen w0*rawDen Z*B) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (radius_represents one (num 4) h4) (by ipra_ring)
  have r1 := rescale_to _ _ _ (rawDen w*rawDen w0*rawDen Z*(num 4*B)) (rawDen w*rawDen w0*rawDen Z*(num 4*B))
    (ofGaussian_represents (Γ := Γ) ComplexLogarithmRemainder.oneCode one (le_refl one)) (by ipra_ring)
  have up : ∀ {q c : PTm n}, (Γ ⊢[PRAAx] represents q c (rawDen w*rawDen w0*rawDen Z*(num 4*B))) →
      (Γ ⊢[PRAAx] represents q (ComplexLogarithmRemainder.scale (rawDen w*rawDen w0*rawDen Z*(num 4*B)) c)
        ((rawDen w*rawDen w0*rawDen Z*(num 4*B))*(rawDen w*rawDen w0*rawDen Z*(num 4*B)))) :=
    fun h => represents_rescale _ _ _ _ h
  have rwZ := qmul_represents _ _ _ _ _ _ hF hF rw rZ
  have first := qmul_represents _ _ _ _ _ _ hF hF rw (qsub_represents _ _ _ _ _ hF rβ rZ)
  have second := qsub_represents _ _ _ _ _ hFF (up r4) (qsub_represents _ _ _ _ _ hFF (up r0) rwZ)
  have third := qsub_represents _ _ _ _ _ hFF (up r4) (qsub_represents _ _ _ _ _ hFF (up r1) (up r0))
  have inner := qadd_represents _ _ _ _ _ hFF (qadd_represents _ _ _ _ _ hFF first second) third
  have rhs := qmul_represents _ _ _ _ _ _ hF hFF rμ inner
  have lhs := represents_rescale _ _ _ ((rawDen w*rawDen w0*rawDen Z*(num 4*B))*(rawDen w*rawDen w0*rawDen Z*(num 4*B)))
    (qsub_represents _ _ _ _ _ hF rw rθ)
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qmul_canonical _ _) hFFF lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;>
    simp only [re_add, im_add, re_sub, im_sub, re_mul, im_mul, re_scale, im_scale, re_one, im_one, radiusNumerator,
      ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;>
    ipra_simps <;> ring

/-- `w ≥ 0`, `Z` real with `|Z| ≤ B`, `|w₀ - wZ| ≤ 1/4` and `|w₀ - 1| ≤ 1/4` (both differences
real) give `w ≥ 1/(2B)`. -/
theorem lower_of_product (w w0 Z B : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] positive w)
    (hZa : Γ ⊢[PRAAx] axis Z) (hZc : Γ ⊢[PRAAx] canonical Z) (hZ : Γ ⊢[PRAAx] bounded Z B one)
    (ha : Γ ⊢[PRAAx] axis (qsub w0 (qmul w Z))) (hd : Γ ⊢[PRAAx] distanceBounded w0 (qmul w Z) one (num 4))
    (ha' : Γ ⊢[PRAAx] axis (qsub w0 qone)) (hd' : Γ ⊢[PRAAx] distanceBounded w0 qone one (num 4)) :
    Γ ⊢[PRAAx] positive (qsub w (radiusPoint one (two*B))) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := by ipra_le 3
  have z0 : Γ ⊢[PRAAx] qsub Z qzero ≐ Z := GaussianRationalReconstruction.qsub_zero_right Z hZc
  have hZ0 : Γ ⊢[PRAAx] distanceBounded Z qzero B one :=
    GaussianRationalReciprocal.bound_congr z0.eqSymm (.eqRefl _) (.eqRefl _) hZ
  have s1 := (two_sided Z qzero B one (le_refl one) (axis_congr z0.eqSymm hZa) hZ0).andE₁
  have s1' : Γ ⊢[PRAAx] positive (qsub (radiusPoint B one) Z) :=
    positive_congr (qsub_congr (.eqRefl _) z0) s1
  have s2 := (two_sided w0 (qmul w Z) one (num 4) h4 ha hd).andE₁
  have s3 := (two_sided w0 qone one (num 4) h4 ha' hd').andE₂
  have sum := positive_add _ _ (positive_add _ _ (positive_multiply _ _ hw s1') s2) s3
  exact positive_congr (lower_identity w w0 Z B hB).eqSymm
    (positive_multiply _ _ (actual_positive_fraction one B hB) sum)

#print axioms slack_radius
#print axioms two_sided
#print axioms relative_of_absolute
#print axioms lower_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogSlack
