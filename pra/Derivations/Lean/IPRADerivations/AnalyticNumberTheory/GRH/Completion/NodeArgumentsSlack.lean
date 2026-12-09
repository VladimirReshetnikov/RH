import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesWeighted

/-!
# Replacing a long truncation by a shorter one inside a relative bound

Notation as in `KernelNodesWeighted`: `relative a b w ε` is `|a - b| ≤ ε w` on the real axis
(both slacks `b + ε w - a` and `a + ε w - b` are nonnegative reals). Write `e_s = 1/2^s`
(`radiusPoint one (unit s)`).

Proved here, as object derivations for free terms:

* `slack_of_bounded`: a nonnegative canonical real `T` with `|T| ≤ 1/L` satisfies
  `1/L - T ≥ 0` (the norm bound read on the nonnegative axis, through a natural representation of
  `T` and `GaussianPositiveRealArithmetic.positive_from_representation`);
* `half_precision`: `e_s = e_(s+1) + e_(s+1)`;
* `slack_left`, `slack_right`: the two slack identities
  `wE + 2e w - a = (wE' + e w - a) + w (e - (E' - E))` and
  `a + 2e w - wE = (a + e w - wE') + w ((E' - E) + e)` for arbitrary Gaussian rationals
  (checked on common representations);
* `relative_of_longer`: if `|a - w E'| ≤ e_(s+1) w` (two-sided, real), `w ≥ 0`,
  `0 ≤ E' - E` and `|E' - E| ≤ e_(s+1)`, then `|a - w E| ≤ e_s w` (two-sided, real).

The last one is the step from a kernel comparison with a long truncation `E' = E_(K')(a_i/2)` to
the node row of `KernelNodesReduction` with a shorter truncation `E = E_(K_j)(a_i/2)`: for
`a_i/2 ≥ 0` the difference `E' - E` is a finite sum of nonnegative Taylor terms.

Not proved here: nothing beyond the displayed hypotheses of each theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsSlack

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply
  positive_from_representation natural_representation)
open GaussianRationalHorner (qadd qmul canonical represents qadd_represents qmul_represents qadd_canonical
  canonical_unique represents_congr represents_rescale positive_product ofGaussian_canonical)
open GaussianRationalMetric (qsub bounded qsub_canonical qsub_represents bounded_to_cleared)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_mul im_mul re_scale im_scale)
open RationalGaussianEmbedding (native)
open KernelNodesWeighted (relative relative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The norm bound on the nonnegative axis as a real slack -/

/-- `T ≥ 0` and `|T| ≤ 1/L` give `1/L - T ≥ 0`. -/
theorem slack_of_bounded (T L : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hc : Γ ⊢[PRAAx] canonical T)
    (hT : Γ ⊢[PRAAx] positive T) (hb : Γ ⊢[PRAAx] bounded T one L) :
    Γ ⊢[PRAAx] positive (qsub (radiusPoint one L) T) := by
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
  have cleared := bounded_to_cleared T _ D one L hD hL rep hb
  have sq : Γ ⊢[PRAAx] le ((L*N)*(L*N)) (D*D) :=
    le_congr ((congrMul (.eqRefl _) hn).eqTrans (by ipra_ring)) (by ipra_ring) cleared
  have hle : Γ ⊢[PRAAx] le (L*N) D := Common.le_of_sq_le sq
  have hE : Γ ⊢[PRAAx] le one (L*D) := positive_product _ _ hL hD
  have hX : Γ ⊢[PRAAx] represents (radiusPoint one L) (ComplexLogarithmRemainder.scale D (radiusNumerator one)) (L*D) :=
    represents_rescale _ _ _ _ (radius_represents one L hL)
  have hT' : Γ ⊢[PRAAx] represents T (ComplexLogarithmRemainder.scale L (native (ZT.ofNat N))) (L*D) :=
    rescale_to _ _ _ _ _ rep (mul_comm D L)
  have sub := qsub_represents _ _ _ _ _ hE hX hT'
  have e := natEq (eq_add_of_le hle)
  apply positive_from_representation _ (monus D (L*N)) (L*D) (qsub_canonical _ _) hE
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) sub
  apply equal_of_values
  · simp only [re_sub, re_scale, radiusNumerator, native, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat]
    simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e
    ipra_simps
    linear_combination e
  · simp only [im_sub, im_scale, radiusNumerator, native, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring

/-- `1/2^s = 1/2^(s+1) + 1/2^(s+1)`. -/
theorem half_precision (s : PTm n) :
    Γ ⊢[PRAAx] radiusPoint one (unit s) ≐
      qadd (radiusPoint one (unit (succ s))) (radiusPoint one (unit (succ s))) := by
  have h1 := unit_positive (Γ := Γ) (succ s)
  have h0 := unit_positive (Γ := Γ) s
  have he := radius_represents (Γ := Γ) one (unit (succ s)) h1
  have rhs := qadd_represents _ _ _ _ _ h1 he he
  have lhs := rescale_to _ _ _ two (unit (succ s)) (radius_represents (Γ := Γ) one (unit s) h0)
    (pw_succ two s).eqSymm
  apply canonical_unique _ _ _ _ (ofGaussian_canonical _ _ h0) (qadd_canonical _ _) h1 lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values
  all_goals simp only [re_add, im_add, re_scale, im_scale, radiusNumerator, ComplexLogarithmRemainder.eval_re_code,
    ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat]
  all_goals ipra_simps
  all_goals ring

/-! ### The slack identities -/

theorem slack_left_from (a w E E' e A W X Y Z D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] represents a A D) (hw : Γ ⊢[PRAAx] represents w W D)
    (hE : Γ ⊢[PRAAx] represents E X D) (hE' : Γ ⊢[PRAAx] represents E' Y D)
    (he : Γ ⊢[PRAAx] represents e Z D) :
    Γ ⊢[PRAAx] qsub (qadd (qmul w E) (qmul (qadd e e) w)) a ≐
      qadd (qsub (qadd (qmul w E') (qmul e w)) a) (qmul w (qsub e (qsub E' E))) := by
  have hDD := positive_product _ _ hD hD
  have ha2 := represents_rescale a A D D ha
  have lhs := qsub_represents _ _ _ _ _ hDD
    (qadd_represents _ _ _ _ _ hDD (qmul_represents _ _ _ _ _ _ hD hD hw hE)
      (qmul_represents _ _ _ _ _ _ hD hD (qadd_represents _ _ _ _ _ hD he he) hw)) ha2
  have rhs := qadd_represents _ _ _ _ _ hDD
    (qsub_represents _ _ _ _ _ hDD
      (qadd_represents _ _ _ _ _ hDD (qmul_represents _ _ _ _ _ _ hD hD hw hE')
        (qmul_represents _ _ _ _ _ _ hD hD he hw)) ha2)
    (qmul_represents _ _ _ _ _ _ hD hD hw
      (qsub_represents _ _ _ _ _ hD he (qsub_represents _ _ _ _ _ hD hE' hE)))
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qadd_canonical _ _) hDD lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;> simp only [re_add,im_add,re_sub,im_sub,re_mul,im_mul,re_scale,im_scale] <;> ring

theorem slack_right_from (a w E E' e A W X Y Z D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] represents a A D) (hw : Γ ⊢[PRAAx] represents w W D)
    (hE : Γ ⊢[PRAAx] represents E X D) (hE' : Γ ⊢[PRAAx] represents E' Y D)
    (he : Γ ⊢[PRAAx] represents e Z D) :
    Γ ⊢[PRAAx] qsub (qadd a (qmul (qadd e e) w)) (qmul w E) ≐
      qadd (qsub (qadd a (qmul e w)) (qmul w E')) (qmul w (qadd (qsub E' E) e)) := by
  have hDD := positive_product _ _ hD hD
  have ha2 := represents_rescale a A D D ha
  have lhs := qsub_represents _ _ _ _ _ hDD
    (qadd_represents _ _ _ _ _ hDD ha2
      (qmul_represents _ _ _ _ _ _ hD hD (qadd_represents _ _ _ _ _ hD he he) hw))
    (qmul_represents _ _ _ _ _ _ hD hD hw hE)
  have rhs := qadd_represents _ _ _ _ _ hDD
    (qsub_represents _ _ _ _ _ hDD
      (qadd_represents _ _ _ _ _ hDD ha2 (qmul_represents _ _ _ _ _ _ hD hD he hw))
      (qmul_represents _ _ _ _ _ _ hD hD hw hE'))
    (qmul_represents _ _ _ _ _ _ hD hD hw
      (qadd_represents _ _ _ _ _ hD (qsub_represents _ _ _ _ _ hD hE' hE) he))
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qadd_canonical _ _) hDD lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;> simp only [re_add,im_add,re_sub,im_sub,re_mul,im_mul,re_scale,im_scale] <;> ring

private theorem common_den (a w E E' e : PTm n) :
    Γ ⊢[PRAAx] le one (rawDen a*rawDen w*rawDen E*rawDen E'*rawDen e) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive w)) (raw_den_positive E))
    (raw_den_positive E')) (raw_den_positive e)

/-- `wE + 2e w - a = (wE' + e w - a) + w (e - (E' - E))`. -/
theorem slack_left (a w E E' e : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qmul w E) (qmul (qadd e e) w)) a ≐
      qadd (qsub (qadd (qmul w E') (qmul e w)) a) (qmul w (qsub e (qsub E' E))) :=
  slack_left_from a w E E' e _ _ _ _ _ _ (common_den a w E E' e)
    (rescale_to a _ _ (rawDen w*rawDen E*rawDen E'*rawDen e) _ (raw_represents a) (by ipra_ring))
    (rescale_to w _ _ (rawDen a*rawDen E*rawDen E'*rawDen e) _ (raw_represents w) (by ipra_ring))
    (rescale_to E _ _ (rawDen a*rawDen w*rawDen E'*rawDen e) _ (raw_represents E) (by ipra_ring))
    (rescale_to E' _ _ (rawDen a*rawDen w*rawDen E*rawDen e) _ (raw_represents E') (by ipra_ring))
    (rescale_to e _ _ (rawDen a*rawDen w*rawDen E*rawDen E') _ (raw_represents e) (by ipra_ring))

/-- `a + 2e w - wE = (a + e w - wE') + w ((E' - E) + e)`. -/
theorem slack_right (a w E E' e : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd a (qmul (qadd e e) w)) (qmul w E) ≐
      qadd (qsub (qadd a (qmul e w)) (qmul w E')) (qmul w (qadd (qsub E' E) e)) :=
  slack_right_from a w E E' e _ _ _ _ _ _ (common_den a w E E' e)
    (rescale_to a _ _ (rawDen w*rawDen E*rawDen E'*rawDen e) _ (raw_represents a) (by ipra_ring))
    (rescale_to w _ _ (rawDen a*rawDen E*rawDen E'*rawDen e) _ (raw_represents w) (by ipra_ring))
    (rescale_to E _ _ (rawDen a*rawDen w*rawDen E'*rawDen e) _ (raw_represents E) (by ipra_ring))
    (rescale_to E' _ _ (rawDen a*rawDen w*rawDen E*rawDen e) _ (raw_represents E') (by ipra_ring))
    (rescale_to e _ _ (rawDen a*rawDen w*rawDen E*rawDen E') _ (raw_represents e) (by ipra_ring))

/-! ### The shorter truncation -/

/-- `|a - w E'| ≤ w/2^(s+1)`, `w ≥ 0`, `0 ≤ E' - E ≤ 1/2^(s+1)` give `|a - w E| ≤ w/2^s`
(two-sided, on the real axis). -/
theorem relative_of_longer (a w E E' s : PTm n) (hw : Γ ⊢[PRAAx] positive w)
    (row : Γ ⊢[PRAAx] relative a (qmul w E') w (radiusPoint one (unit (succ s))))
    (hT : Γ ⊢[PRAAx] positive (qsub E' E))
    (hb : Γ ⊢[PRAAx] bounded (qsub E' E) one (unit (succ s))) :
    Γ ⊢[PRAAx] relative a (qmul w E) w (radiusPoint one (unit s)) := by
  let e := radiusPoint one (unit (succ s))
  have he : Γ ⊢[PRAAx] positive e :=
    GaussianPositiveExponentialTermBound.actual_positive_fraction one _ (unit_positive _)
  have gap : Γ ⊢[PRAAx] positive (qsub e (qsub E' E)) :=
    slack_of_bounded _ _ (unit_positive _) (qsub_canonical _ _) hT hb
  have left : Γ ⊢[PRAAx] positive (qsub (qadd (qmul w E) (qmul (qadd e e) w)) a) :=
    positive_congr (slack_left a w E E' e).eqSymm (positive_add _ _ row.andE₁ (positive_multiply _ _ hw gap))
  have right : Γ ⊢[PRAAx] positive (qsub (qadd a (qmul (qadd e e) w)) (qmul w E)) :=
    positive_congr (slack_right a w E E' e).eqSymm
      (positive_add _ _ row.andE₂ (positive_multiply _ _ hw (positive_add _ _ hT he)))
  have both : Γ ⊢[PRAAx] relative a (qmul w E) w (qadd e e) := .andI left right
  exact relative_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (half_precision s).eqSymm both

#print axioms slack_of_bounded
#print axioms relative_of_longer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NodeArgumentsSlack
