import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowLogAntisymmetry

/-!
# The factor of the product law against the truncated exponential of the named-log argument

Notation as in `WindowLogProduct`: for `N, b ≥ 1`, `λ_P = GaussianPositiveRationalLogarithm.sample P N b`
(the sample of the named logarithm of `N/b` at the log clock `P`), the shift `u/v`, its half
`ρ = (1/2)(u/v)` (`halfRate u v`), the named-log argument `h = (u/v) λ_P / 2`
(`halfPoint (qmul (radiusPoint u v) λ_P)`), and the factor
`Z = factor N b (J₁/W) (-ρ) q` of `WindowLogProduct.product_law` (the sample of the named
exponential of `-ρ · log(b/N)`). Write `V = U + 1` and `E_K` for the truncated exponential.

Proved here, as object derivations for free terms:

* `rate_step`, `rate_zero`: the two exact constant identities used with `product_law`: for
  `c = u w₀`, `W = w₀ · 2v` (with `v, w₀ ≥ 1`, resp. also `u ≥ 1`):
  `(J+c)/W - ρ = J/W` and `(J+c)/W - ((J+c)/c) ρ = 0/W`;
* `sample_close`: every exponent sample `-ρ λ'_e` (`λ'_e` the sample of the named logarithm of
  `b/N` at any clock `e`) satisfies `|-ρ λ'_e - h| ≤ 7 (2^-P + 2^-e) u/(2v)`
  (`WindowLogAntisymmetry.log_antisymmetry`);
* `sample_near`: under `|h| ≤ U` and the guards `3^V · 7u · 2^(m+2) ≤ 2^P v` and
  `3^V · 7u · 2^(m+2) ≤ 2^q v`, for every clock `e ≥ q`:
  `|-ρ λ'_e - h| ≤ 1/(3^V 2^(m+2))` and `|-ρ λ'_e| ≤ V`;
* `factor_close`: under the same hypotheses and `m+2 ≤ q`, `16V + (m+2) + 1 ≤ d+1`:
  `|Z - E_(d+1)(h)| ≤ 2^-m`, `Z - E_(d+1)(h)` is real, and `|Z| ≤ 1 + 3^V V`. The factor is a long
  truncation of the exponential at an exponent sample (`factor_reference`, error `2^-k ≤ 2^-(m+2)`),
  which is within `2^-(m+2)` of `E_(d+1)` at the same sample (`SlackScheduleTail.taylor_tail_precision`),
  which is within `2^-(m+2)` of `E_(d+1)(h)` (Lipschitz bound `3^V` on the disk of radius `V`);
* `low_factor`: for a real `γ` with `|γ| ≤ T`, the factor `Z'` of the exponent `-(γρ) log(b/N)`
  is real, canonical and `|Z'| ≤ 1 + 3^(TV) (TV)`.

Not proved here: the displayed hypotheses (the bound `|h| ≤ U` and the clock and order guards).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogFactor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_bounded)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianRationalHorner (qzero qadd qmul canonical represents qadd_represents qmul_represents qadd_canonical
  qmul_canonical canonical_unique represents_congr represents_rescale positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical qsub_represents
  qnegative_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (rescale_to qadd_congr qsub_congr qmul_congr)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_triangle_same distance_symmetric)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_mul im_mul re_neg im_neg re_scale im_scale)
open RationalGaussianEmbedding (axis axis_congr axis_add axis_negative axis_multiply)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRadiusExponentialName (inputPrecision index)
open GaussianExponentialReference (unit_monotone dyadic_weaken)
open GaussianExponentialAddition (unit_near_bound)
open PrimeRemainderPositiveLaplaceRationalExponential (exponentF)
open ChartRecentringCoefficients (qsub_mul_right)
open KernelNodesTerm (halfPoint)
open KernelNodesIdentity (truncatedExp)
open KernelExpLog (exp_axis)
open WindowLogAntisymmetry (log_antisymmetry neg_mul)
open WindowLogProduct (expData expRadius productClock factor logClock query_at factor_at factor_reference
  product_clock_le exp_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- Half the shift: `ρ = (1/2)(u/v)`. -/
def halfRate (u v : PTm n) : PTm n := qmul (radiusPoint one two) (radiusPoint u v)

/-! ### Constant identities -/

/-- `(J + u w₀)/(w₀ 2v) - (1/2)(u/v) = J/(w₀ 2v)`. -/
theorem rate_step (J u v w : PTm n) (hv : Γ ⊢[PRAAx] le one v) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] qadd (radiusPoint (J+u*w) (w*(two*v))) (qnegative (halfRate u v)) ≐ radiusPoint J (w*(two*v)) := by
  have h2v : Γ ⊢[PRAAx] le one (two*v) := positive_product _ _ Common.one_le_two hv
  have hW : Γ ⊢[PRAAx] le one (w*(two*v)) := positive_product _ _ hw h2v
  have hD : Γ ⊢[PRAAx] le one (w*(two*v)*(two*v)) := positive_product _ _ hW h2v
  have r1 := represents_rescale _ _ _ (two*v) (radius_represents (J+u*w) (w*(two*v)) hW)
  have rρ := rescale_to _ _ _ (w*(two*v)) (w*(two*v)*(two*v))
    (qmul_represents _ _ _ _ _ _ Common.one_le_two hv (radius_represents one two Common.one_le_two)
      (radius_represents u v hv)) (by ipra_ring)
  have lhs := qadd_represents _ _ _ _ _ hD r1 (qnegative_represents _ _ _ rρ)
  have rhs := represents_rescale _ _ _ (two*v) (radius_represents J (w*(two*v)) hW)
  apply canonical_unique _ _ _ _ (qadd_canonical _ _) (GaussianRationalHorner.ofGaussian_canonical _ _ hW) hD lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;>
    simp only [re_add, im_add, re_mul, im_mul, re_neg, im_neg, re_scale, im_scale, radiusNumerator,
      ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;>
    ipra_simps <;> ring

/-- `(J + c)/(w₀ 2v) - ((J+c)/c)(1/2)(u/v) = 0/(w₀ 2v)` for `c = u w₀`. -/
theorem rate_zero (J u v w : PTm n) (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v)
    (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] qadd (radiusPoint (J+u*w) (w*(two*v)))
        (qnegative (qmul (radiusPoint (J+u*w) (u*w)) (halfRate u v))) ≐ radiusPoint zero (w*(two*v)) := by
  have h2v : Γ ⊢[PRAAx] le one (two*v) := positive_product _ _ Common.one_le_two hv
  have hc : Γ ⊢[PRAAx] le one (u*w) := positive_product _ _ hu hw
  have hW : Γ ⊢[PRAAx] le one (w*(two*v)) := positive_product _ _ hw h2v
  have hcv : Γ ⊢[PRAAx] le one (u*w*(two*v)) := positive_product _ _ hc h2v
  have hD : Γ ⊢[PRAAx] le one (w*(two*v)*(u*w*(two*v))) := positive_product _ _ hW hcv
  have r1 := represents_rescale _ _ _ (u*w*(two*v)) (radius_represents (J+u*w) (w*(two*v)) hW)
  have rγρ := rescale_to _ _ _ (w*(two*v)) (w*(two*v)*(u*w*(two*v)))
    (qmul_represents _ _ _ _ _ _ hc h2v (radius_represents (J+u*w) (u*w) hc)
      (qmul_represents _ _ _ _ _ _ Common.one_le_two hv (radius_represents one two Common.one_le_two)
        (radius_represents u v hv))) (by ipra_ring)
  have lhs := qadd_represents _ _ _ _ _ hD r1 (qnegative_represents _ _ _ rγρ)
  have rhs := represents_rescale _ _ _ (u*w*(two*v)) (radius_represents zero (w*(two*v)) hW)
  apply canonical_unique _ _ _ _ (qadd_canonical _ _) (GaussianRationalHorner.ofGaussian_canonical _ _ hW) hD lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;>
    simp only [re_add, im_add, re_mul, im_mul, re_neg, im_neg, re_scale, im_scale, radiusNumerator,
      ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_ofNat] <;>
    ipra_simps <;> ring

/-- `(-(g r)) x = g ((-r) x)`. -/
theorem neg_product (g r x : PTm n) : Γ ⊢[PRAAx] qmul (qnegative (qmul g r)) x ≐ qmul g (qmul (qnegative r) x) := by
  have hg := raw_den_positive (Γ := Γ) g
  have hr := raw_den_positive (Γ := Γ) r
  have hx := raw_den_positive (Γ := Γ) x
  have lhs := qmul_represents _ _ _ _ _ _ (positive_product _ _ hg hr) hx
    (qnegative_represents _ _ _ (qmul_represents _ _ _ _ _ _ hg hr (raw_represents (Γ := Γ) g) (raw_represents (Γ := Γ) r)))
    (raw_represents (Γ := Γ) x)
  have rhs := qmul_represents _ _ _ _ _ _ hg (positive_product _ _ hr hx) (raw_represents (Γ := Γ) g)
    (qmul_represents _ _ _ _ _ _ hr hx (qnegative_represents _ _ _ (raw_represents (Γ := Γ) r)) (raw_represents (Γ := Γ) x))
  apply canonical_unique _ _ _ _ (qmul_canonical _ _) (qmul_canonical _ _)
    (positive_product _ _ (positive_product _ _ hg hr) hx) lhs
  apply represents_congr (.eqRefl _) ?_ (by ipra_ring) rhs
  apply equal_of_values <;> simp only [re_mul, im_mul, re_neg, im_neg] <;> ring

/-! ### Exponent samples against the named-log argument -/

theorem half_eq (u v l : PTm n) : Γ ⊢[PRAAx] halfPoint (qmul (radiusPoint u v) l) ≐ qmul l (halfRate u v) :=
  (qmul_associative _ _ _).eqSymm.eqTrans (qmul_commutative _ _)

theorem rate_bounded (u v : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] bounded (halfRate u v) (one*u) (two*v) :=
  bounded_product _ _ _ _ _ _ Common.one_le_two hv (radius_bounded one two Common.one_le_two) (radius_bounded u v hv)

theorem rate_axis (u v : PTm n) (hv : Γ ⊢[PRAAx] le one v) : Γ ⊢[PRAAx] axis (halfRate u v) :=
  axis_multiply _ _ (actual_positive_fraction one two Common.one_le_two).andE₁ (actual_positive_fraction u v hv).andE₁

/-- `|-ρ λ'_e - h| ≤ 7 (2^-P + 2^-e) u/(2v)`. -/
theorem sample_close (N b u v P e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] distanceBounded (qmul (qnegative (halfRate u v)) (GaussianPositiveRationalLogarithm.sample e b N))
      (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b)))
      (num 7*(unit P+unit e)*(one*u)) (unit P*unit e*(two*v)) := by
  let l := GaussianPositiveRationalLogarithm.sample P N b
  let l' := GaussianPositiveRationalLogarithm.sample e b N
  have hB : Γ ⊢[PRAAx] le one (unit P*unit e) := positive_product _ _ (unit_positive P) (unit_positive e)
  have anti := distance_symmetric _ _ _ _ hB (log_antisymmetry N b P e hN hb)
  have prod := bounded_product _ _ _ _ _ _ hB (positive_product _ _ Common.one_le_two hv) anti (rate_bounded u v hv)
  have eq : Γ ⊢[PRAAx] qsub (qmul (qnegative (halfRate u v)) l') (halfPoint (qmul (radiusPoint u v) l)) ≐
      qmul (qsub (qsub qzero l') l) (halfRate u v) :=
    (qsub_congr (neg_mul _ l') (half_eq u v l)).eqTrans (qsub_mul_right _ _ _)
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) prod

/-- Under `|h| ≤ U` and the two clock guards, every exponent sample at a clock `e ≥ q` is within
`1/(3^V 2^(m+2))` of `h` and has modulus at most `V = U + 1`. -/
theorem sample_near (N b u v P e q U m : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] le one v) (hqe : Γ ⊢[PRAAx] le q e)
    (hh : Γ ⊢[PRAAx] bounded (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))) U one)
    (gP : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ m))) (unit P*v))
    (gq : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ m))) (unit q*v)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (qnegative (halfRate u v)) (GaussianPositiveRationalLogarithm.sample e b N))
        (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b)))
        one (pw (num 3) (U+one)*unit (succ (succ m))) ⋏
      bounded (qmul (qnegative (halfRate u v)) (GaussianPositiveRationalLogarithm.sample e b N)) (U+one) one := by
  have close := sample_close N b u v P e hN hb hv
  have ge : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ m))) (unit e*v) :=
    le_trans gq (mul_le_mul_right v (unit_monotone hqe))
  have h3 : Γ ⊢[PRAAx] le one (pw (num 3) (U+one)) := pw_one_le (by ipra_le 2) _
  have hQ : Γ ⊢[PRAAx] le one (pw (num 3) (U+one)*unit (succ (succ m))) := positive_product _ _ h3 (unit_positive _)
  have hB : Γ ⊢[PRAAx] le one (unit P*unit e*(two*v)) :=
    positive_product _ _ (positive_product _ _ (unit_positive P) (unit_positive e)) (positive_product _ _ Common.one_le_two hv)
  have d := distance_radius_mono _ _ _ _ one _ hB hQ (by ipra_le 𝔞 (unit P)*sl ge+𝔞 (unit e)*sl gP) close
  have grow : Γ ⊢[PRAAx] le (unit (succ (succ m))) (pw (num 3) (U+one)*unit (succ (succ m))) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h3)
  have d' := distance_radius_mono_den (unit_positive _) grow d
  exact .andI d (unit_near_bound _ _ U _ (qmul_canonical _ _) hh d')

/-! ### The factor -/

/-- `|Z - E_(d+1)(h)| ≤ 2^-m`, `Z - E_(d+1)(h)` real, and `|Z| ≤ 1 + 3^V V`, for the factor `Z` of
the exponent `-ρ log(b/N)`. -/
theorem factor_close (N b u v J₁ W P q U m d : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] le one v)
    (hh : Γ ⊢[PRAAx] bounded (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))) U one)
    (gP : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ m))) (unit P*v))
    (gq : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ m))) (unit q*v))
    (gm : Γ ⊢[PRAAx] le (succ (succ m)) q)
    (gd : Γ ⊢[PRAAx] le (num 16*(U+one)+succ (succ m)+one) (succ d)) :
    Γ ⊢[PRAAx] distanceBounded (factor N b (radiusPoint J₁ W) (qnegative (halfRate u v)) q)
        (truncatedExp (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))) (succ d))
        one (unit m) ⋏
      axis (qsub (factor N b (radiusPoint J₁ W) (qnegative (halfRate u v)) q)
        (truncatedExp (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))) (succ d))) ⋏
      bounded (factor N b (radiusPoint J₁ W) (qnegative (halfRate u v)) q) (one+pw (num 3) (U+one)*(U+one)) one := by
  let r := qnegative (halfRate u v)
  let r₁ := radiusPoint J₁ W
  let R := expRadius N b r₁ r
  let k := productClock N b r₁ r q
  let j := inputPrecision R k
  let e := logClock N b r j
  let y := expData N b r
  let h := halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))
  let z := qmul r (GaussianPositiveRationalLogarithm.sample e b N)
  let Z := factor N b r₁ r q
  let i := index R k
  have hqk : Γ ⊢[PRAAx] le q k := product_clock_le N b r₁ r q
  have hkj : Γ ⊢[PRAAx] le k j := le_trans (le_add_right _ _) (le_add_right _ _)
  have hje : Γ ⊢[PRAAx] le j e := le_add_right _ _
  have hqe : Γ ⊢[PRAAx] le q e := le_trans hqk (le_trans hkj hje)
  have near := sample_near N b u v P e q U m hN hb hv hqe hh gP gq
  have eq_q : Γ ⊢[PRAAx] ap2 exponentF j y ≐ z := query_at N b r j
  have hm : Γ ⊢[PRAAx] le one (unit (succ (succ m))) := unit_positive _
  -- the factor against a long truncation at the sample `z`
  have ref := factor_reference N b r₁ r q j (i+d) hN hb (le_refl _) (le_add_right _ _)
  have reshape : Γ ⊢[PRAAx] scalarSum (ap2 exponentF j y) (i+d) ≐ truncatedExp z (succ d+i) :=
    GaussianRationalFiniteSum.sum_index_congr scalarBody (by ipra_ring) eq_q
  have ref' := distance_symmetric _ _ _ _ hm
    (dyadic_weaken _ _ _ _ _ (le_trans gm hqk) (distance_congr reshape (.eqRefl _) (.eqRefl _) (.eqRefl _) ref))
  -- the tail of the long truncation
  have tail := SlackScheduleTail.taylor_tail_precision z (U+one) (succ d) (succ (succ m)) i near.andE₂ gd
  -- the Lipschitz step from `z` to `h`
  have hhV : Γ ⊢[PRAAx] bounded h (U+one) one :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (mul_le_mul_right one (le_add_right U one)) hh
  have h3 : Γ ⊢[PRAAx] le one (pw (num 3) (U+one)) := pw_one_le (by ipra_le 2) _
  have hQ : Γ ⊢[PRAAx] le one (pw (num 3) (U+one)*unit (succ (succ m))) := positive_product _ _ h3 hm
  have lip := GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz z h (U+one) one _ d hQ near.andE₂ hhV near.andE₁
  have lip' : Γ ⊢[PRAAx] distanceBounded (truncatedExp z (succ d)) (truncatedExp h (succ d)) one (unit (succ (succ m))) :=
    distance_radius_mono _ _ _ _ _ _ hQ hm (by ipra_le 0) lip
  have sum := distance_triangle_same _ _ _ _ _ _ hm (distance_triangle_same _ _ _ _ _ _ hm ref' tail) lip'
  have e2 : Γ ⊢[PRAAx] unit (succ (succ m)) ≐ two*(two*unit m) :=
    (pw_succ two (succ m)).eqTrans ((congrMul (pw_succ two m) (.eqRefl two)).eqTrans
      (by unfold GaussianCoefficientNameBounds.unit; ipra_ring))
  have four : Γ ⊢[PRAAx] le (((one+one)+one)*unit m) (one*unit (succ (succ m))) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl one) e2.eqSymm) (by ipra_le 𝔞 (unit m))
  have close := distance_radius_mono _ _ _ _ _ _ hm (unit_positive m) four sum
  -- reality and size of the factor
  have eZ : Γ ⊢[PRAAx] Z ≐ scalarSum z i :=
    (factor_at N b r₁ r q).eqTrans (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) eq_q)
  have az : Γ ⊢[PRAAx] axis z :=
    axis_multiply _ _ (axis_negative _ (rate_axis u v hv)) (GaussianPositiveRationalLogarithm.sample_axis _ _ _)
  have aZ : Γ ⊢[PRAAx] axis Z := axis_congr eZ.eqSymm (exp_axis z (succ i) az)
  have ah : Γ ⊢[PRAAx] axis h :=
    axis_multiply _ _ (actual_positive_fraction one two Common.one_le_two).andE₁
      (axis_multiply _ _ (actual_positive_fraction u v hv).andE₁ (GaussianPositiveRationalLogarithm.sample_axis _ _ _))
  have ad : Γ ⊢[PRAAx] axis (qsub Z (truncatedExp h (succ d))) := axis_add _ _ aZ (axis_negative _ (exp_axis h _ ah))
  have bq : Γ ⊢[PRAAx] bounded (ap2 exponentF j y) (U+one) one := bound_congr eq_q.eqSymm (.eqRefl _) (.eqRefl _) near.andE₂
  have bZ := bound_congr (factor_at N b r₁ r q).eqSymm (.eqRefl _) (.eqRefl _)
    (exp_bound _ (U+one) i (GaussianNameArithmetic.multiply_canonical _ _ _ _ _) bq)
  exact .andI close (.andI ad bZ)

/-- For a real `γ` with `|γ| ≤ T`, the factor `Z'` of the exponent `-(γρ) log(b/N)` is real,
canonical and `|Z'| ≤ 1 + 3^(TV) (TV)`. -/
theorem low_factor (N b u v J₁ W γ T P q U m : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] le one v) (hγ : Γ ⊢[PRAAx] bounded γ T one) (aγ : Γ ⊢[PRAAx] axis γ)
    (hh : Γ ⊢[PRAAx] bounded (halfPoint (qmul (radiusPoint u v) (GaussianPositiveRationalLogarithm.sample P N b))) U one)
    (gP : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ m))) (unit P*v))
    (gq : Γ ⊢[PRAAx] le (pw (num 3) (U+one)*(num 7*u)*unit (succ (succ m))) (unit q*v)) :
    Γ ⊢[PRAAx] bounded (factor N b (radiusPoint J₁ W) (qnegative (qmul γ (halfRate u v))) q)
        (one+pw (num 3) (T*(U+one))*(T*(U+one))) one ⋏
      (axis (factor N b (radiusPoint J₁ W) (qnegative (qmul γ (halfRate u v))) q) ⋏
        canonical (factor N b (radiusPoint J₁ W) (qnegative (qmul γ (halfRate u v))) q)) := by
  let r := qnegative (qmul γ (halfRate u v))
  let r₁ := radiusPoint J₁ W
  let R := expRadius N b r₁ r
  let k := productClock N b r₁ r q
  let j := inputPrecision R k
  let e := logClock N b r j
  let y := expData N b r
  let l' := GaussianPositiveRationalLogarithm.sample e b N
  let i := index R k
  have hqe : Γ ⊢[PRAAx] le q e :=
    le_trans (product_clock_le N b r₁ r q) (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _))
  have near := sample_near N b u v P e q U m hN hb hv hqe hh gP gq
  have eq_q : Γ ⊢[PRAAx] ap2 exponentF j y ≐ qmul γ (qmul (qnegative (halfRate u v)) l') :=
    (query_at N b r j).eqTrans (neg_product γ (halfRate u v) l')
  have bz : Γ ⊢[PRAAx] bounded (qmul γ (qmul (qnegative (halfRate u v)) l')) (T*(U+one)) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) hγ near.andE₂)
  have bq : Γ ⊢[PRAAx] bounded (ap2 exponentF j y) (T*(U+one)) one := bound_congr eq_q.eqSymm (.eqRefl _) (.eqRefl _) bz
  have eZ := factor_at (Γ := Γ) N b r₁ r q
  have bZ := bound_congr eZ.eqSymm (.eqRefl _) (.eqRefl _)
    (exp_bound _ (T*(U+one)) i (GaussianNameArithmetic.multiply_canonical _ _ _ _ _) bq)
  have az : Γ ⊢[PRAAx] axis (ap2 exponentF j y) :=
    axis_congr eq_q.eqSymm (axis_multiply _ _ aγ (axis_multiply _ _ (axis_negative _ (rate_axis u v hv))
      (GaussianPositiveRationalLogarithm.sample_axis _ _ _)))
  exact .andI bZ (.andI (axis_congr eZ.eqSymm (exp_axis _ (succ i) az)) (WindowLogProduct.factor_canonical _ _ _ _ _))

#print axioms rate_step
#print axioms rate_zero
#print axioms factor_close
#print axioms low_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowLogFactor
