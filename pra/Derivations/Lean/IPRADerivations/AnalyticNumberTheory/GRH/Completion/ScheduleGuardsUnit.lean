import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorMixedScalars
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows
import IPRADerivations.Foundations.PowerTactics

/-!
# The step constant of the anchor factor is at most one on the negative real axis

`AnchorGermOverlap.stepConstant κ K = E_K(κ/2) = ∑_{j ≤ K} (κ/2)^j/j!` is the rational value of
`exp(κ/2)`, the ratio of the constants of the anchor factor at consecutive stages
(`AnchorMixedScalars`). The path of the continuation runs to the left, so `κ` is a negative real and
`exp(κ/2) < 1`. Here this is derived for the truncated sum at the degree of the schedule,
`K = anchorDegree R p` (`GaussianScalarExponentialProductTail.rectangleCutoff`), for a negative
rational of ANY size `|κ/2| = A/B ≤ R` (the grid does not bound `|κ| = r·ln 2·(u/v')` by a constant,
so the alternating-series argument for `|κ/2| ≤ 1` would not cover it). With `y = A/B > 0`:

  `|E_K(−y)·E_K(y) − 1| ≤ 2^(−p)`  (the addition law with errors,
  `actual_scalar_product_dyadic`, and `E_K(0) = 1`),   `E_K(y) ≥ 1 + y`  (positive terms),

hence `|E_K(−y)| ≤ (1 + 2^(−p))/(1 + y) ≤ 1` as soon as `2^(−p) ≤ y`, i.e. `B ≤ A·2^p`.

Proved here, as object derivations for free terms:

* `cancel_lower`: `|d·q| ≤ E/K` and `|q| ≥ A/B` give `|d| ≤ (E·B)/(K·A)`;
* `first_order_sum`: `E_1(A/B) = (B+A)/B`; `exponential_lower`: `|E_K(A/B)| ≥ (B+A)/B` for `1 ≤ K`;
* `inverse_product`: `|E_K(−A/B)·E_K(A/B)| ≤ (2^p+1)/2^p` for `K = anchorDegree R p`, `A/B ≤ R`;
* `exponential_unit`: **`|E_K(−A/B)| ≤ 1`** for `K = anchorDegree R p`, `1 ≤ B, R`, `A ≤ R·B`,
  `B ≤ A·2^p` (so `A ≥ 1`);
* `step_constant_unit`: **`|stepConstant κ (anchorDegree R p)| ≤ 1`** if `κ/2 = −A/B` (as codes:
  `qmul κ half ≐ qnegative (radiusPoint A B)`) under the same order hypotheses;
* `step_constant_unit_rate`: the same for `κ = −a/b` (`κ ≐ qnegative (radiusPoint a b)`), with
  `a ≤ 2·R·b` and `2·b ≤ a·2^p`; `step_constant_unit_zero`: the case `κ/2 = 0`;
* `schedule_scalar_unit`: `|lam0·st^t| ≤ Λ0` for every `t` if `|lam0| ≤ Λ0` and `|st| ≤ 1`: in
  `AnchorMixedScalars.schedule_scalar_bound` one may take `L = 1`, `Λ = Λ0`.

Not proved here: that the rate `κ` of the continuation is a negative rational is a hypothesis
(`hneg`), as are the order relations `1 ≤ B`, `1 ≤ R`, `A ≤ R·B` (`|κ/2| ≤ R`) and
`B ≤ A·2^p` (the precision `p` of the change of centre exceeds the binary length of the denominator
of `κ/2`). For `κ` with a nonzero imaginary part the bound `|E_K(κ/2)| ≤ 1` is not derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsUnit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply radius_one)
open GaussianRationalHorner (qadd qmul canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalReciprocal (reciprocal power bound_congr bounded_product bounded_sum bounded_negative
  qone_bounded)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalPolynomialExponential (scalarBody scalarSum inverseFactorial scalar_sum_zero
  scalar_sum_succ)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open AnchorGermOverlap (stepConstant anchorDegree)
open AnchorMixedScalars (schedule_scalar_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_two : Γ ⊢[PRAAx] le (one : PTm n) two := le_succ_self one

/-! ### Cancelling a factor bounded below -/

/-- `|d·q| ≤ E/K` and `|q| ≥ A/B` give `|d| ≤ (E·B)/(K·A)`. -/
theorem cancel_lower (d q E K A B : PTm n) (hd : Γ ⊢[PRAAx] canonical d)
    (hK : Γ ⊢[PRAAx] le one K) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] lower q A B) (h : Γ ⊢[PRAAx] bounded (qmul d q) E K) :
    Γ ⊢[PRAAx] bounded d (E*B) (K*A) := by
  have inv := inverse_bound q A B hA hB hq
  have unit := reciprocal_identity_of_lower q A B hA hB hq
  have cancel : Γ ⊢[PRAAx] qmul (qmul d q) (reciprocal q) ≐ d :=
    (GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl d) unit).eqTrans (GaussianReciprocalHorner.qmul_one_right d hd))
  exact bound_congr cancel (.eqRefl _) (.eqRefl _) (bounded_product _ _ _ _ _ _ hK hA h inv)

/-! ### The lower bound `E_K(y) ≥ 1 + y` on the positive axis -/

/-- `E_1(A/B) = (B+A)/B`. -/
theorem first_order_sum (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] scalarSum (radiusPoint A B) one ≐ radiusPoint (B+A) B := by
  have e0 := scalar_sum_succ (Γ := Γ) (radiusPoint A B) zero
  have t := GaussianPositiveExponentialTermBound.term_fraction (Γ := Γ) A B (succ zero) hB
  have f1 : Γ ⊢[PRAAx] Products.fact (succ zero : PTm n) ≐ one :=
    (fact_succ zero zero).eqTrans ((congrMul (fact_zero zero) (.eqRefl _)).eqTrans (one_mul _))
  have t' : Γ ⊢[PRAAx] qmul (inverseFactorial (succ zero)) (power (radiusPoint A B) (succ zero)) ≐
      radiusPoint A B :=
    t.eqTrans (radius_congr (pw_one A) ((congrMul f1 (pw_one B)).eqTrans (one_mul B)))
  have u : Γ ⊢[PRAAx] scalarSum (radiusPoint A B) zero ≐ radiusPoint B B :=
    (scalar_sum_zero _).eqTrans (radius_one.eqSymm.eqTrans
      ((radius_rescale one one B (le_refl one) hB).eqSymm.eqTrans
        (radius_congr (one_mul B) (one_mul B))))
  exact e0.eqTrans ((qadd_congr u t').eqTrans (radius_add_same B A B hB))

/-- `|E_K(A/B)| ≥ (B+A)/B` for `1 ≤ K`. -/
theorem exponential_lower (A B K : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lower (scalarSum (radiusPoint A B) K) (B+A) B := by
  have hp := GaussianPositiveExponentialTermBound.actual_positive_fraction (Γ := Γ) A B hB
  have mono := GaussianPositiveExponentialOrder.argument_and_cutoff_monotone (radiusPoint A B)
    (radiusPoint A B) one K hp hp (RationalArgmin.reflexive _) hK
  exact GaussianPositiveExponentialTermBound.as_lower_bound _ (B+A) B
    (GaussianPositiveExponentialProduct.positive_scalar_sum _ _ hp)
    (GaussianRationalFiniteSum.sum_canonical _ _ _) hB
    (RationalArgmin.rationalLE_congr (congrFst (first_order_sum A B hB)) (.eqRefl _) mono)

/-! ### The product `E_K(−y)·E_K(y)` -/

/-- `|E_K(−A/B)·E_K(A/B)| ≤ (2^p+1)/2^p` for `K = anchorDegree R p` and `A/B ≤ R`. -/
theorem inverse_product (A B R p : PTm n) (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (R*B)) :
    Γ ⊢[PRAAx] bounded (qmul (scalarSum (qnegative (radiusPoint A B)) (anchorDegree R p))
      (scalarSum (radiusPoint A B) (anchorDegree R p))) (pw two p+one) (pw two p) := by
  have hy : Γ ⊢[PRAAx] bounded (radiusPoint A B) R one :=
    bounded_radius_mono _ A B R one hB (le_refl one)
      (le_congr (Common.mul_one_right' A) (.eqRefl _) hAR) (radius_bounded A B hB)
  have hq : Γ ⊢[PRAAx] bounded (qnegative (radiusPoint A B)) R one :=
    bounded_negative _ R one (le_refl one) hy
  have prod := GaussianScalarExponentialProductTail.actual_scalar_product_dyadic (Γ := Γ)
    (radiusPoint A B) (qnegative (radiusPoint A B)) R p hR hy hq
  have zero : Γ ⊢[PRAAx] scalarSum (qadd (radiusPoint A B) (qnegative (radiusPoint A B)))
      (GaussianScalarExponentialProductTail.rectangleCutoff R p) ≐ GaussianRationalReciprocal.qone :=
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _)
      (GaussianCoefficientNormOrder.qsub_self (radiusPoint A B))).eqTrans
      (GaussianGammaCanonicalTailExponential.scalar_zero_point _)
  have dist : Γ ⊢[PRAAx] bounded
      (qsub (qmul (scalarSum (radiusPoint A B) (GaussianScalarExponentialProductTail.rectangleCutoff R p))
          (scalarSum (qnegative (radiusPoint A B)) (GaussianScalarExponentialProductTail.rectangleCutoff R p)))
        GaussianRationalReciprocal.qone) one (pw two p) :=
    GaussianRationalDistanceOrder.distance_congr (.eqRefl _) zero (.eqRefl _) (.eqRefl _) prod
  have sum := bounded_sum _ _ one one one (pw two p) (le_refl one) (pw_one_le one_le_two p)
    (qone_bounded (Γ := Γ)) dist
  have b1 := bound_congr
    (GaussianRationalLinearProduct.add_sub_right _ _ (GaussianRationalHorner.qmul_canonical _ _))
    (by ipra_ring : Γ ⊢[PRAAx] one*pw two p+one*one ≐ pw two p+one)
    (by ipra_ring : Γ ⊢[PRAAx] one*pw two p ≐ pw two p) sum
  exact bound_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) (.eqRefl _) (.eqRefl _) b1

/-! ### The bound -/

theorem anchor_degree_positive (R p : PTm n) : Γ ⊢[PRAAx] le one (anchorDegree R p) := by
  unfold anchorDegree GaussianScalarExponentialProductTail.rectangleCutoff
    GaussianScalarExponentialProductTail.reserve
  ipra_le!

/-- **`|E_K(−A/B)| ≤ 1`** for `K = anchorDegree R p`, `1 ≤ B, R`, `A ≤ R·B`, `B ≤ A·2^p`. -/
theorem exponential_unit (A B R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hB : Γ ⊢[PRAAx] le one B) (hAR : Γ ⊢[PRAAx] le A (R*B)) (hp : Γ ⊢[PRAAx] le B (A*pw two p)) :
    Γ ⊢[PRAAx] bounded (scalarSum (qnegative (radiusPoint A B)) (anchorDegree R p)) one one := by
  have low := exponential_lower A B (anchorDegree R p) hB (anchor_degree_positive R p)
  have prod := inverse_product A B R p hR hB hAR
  have hBA : Γ ⊢[PRAAx] le one (B+A) := le_trans hB (le_add_right B A)
  have hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le one_le_two p
  have c := cancel_lower _ _ _ _ (B+A) B (GaussianRationalFiniteSum.sum_canonical _ _ _) hP hBA hB
    low prod
  refine bounded_radius_mono _ _ _ one one (positive_product _ _ hP hBA) (le_refl one) ?_ c
  ipra_le! with [hp]

/-- **`|stepConstant κ (anchorDegree R p)| ≤ 1` for a negative rational `κ/2 = −A/B`.** -/
theorem step_constant_unit (κ A B R p : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul κ LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (R*B)) (hp : Γ ⊢[PRAAx] le B (A*pw two p)) :
    Γ ⊢[PRAAx] bounded (stepConstant κ (anchorDegree R p)) one one := by
  unfold stepConstant
  exact bound_congr (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) hneg.eqSymm)
    (.eqRefl _) (.eqRefl _) (exponential_unit A B R p hR hB hAR hp)

/-- The same for `κ = −a/b`: `κ/2 = −a/(2b)`. -/
theorem step_constant_unit_rate (κ a b R p : PTm n)
    (hneg : Γ ⊢[PRAAx] κ ≐ qnegative (radiusPoint a b))
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b)
    (haR : Γ ⊢[PRAAx] le a (two*(R*b))) (hp : Γ ⊢[PRAAx] le (two*b) (a*pw two p)) :
    Γ ⊢[PRAAx] bounded (stepConstant κ (anchorDegree R p)) one one := by
  have half : Γ ⊢[PRAAx] qmul κ LogDerivGermOverlap.half ≐ qnegative (radiusPoint (a*one) (b*two)) :=
    (qmul_congr hneg (.eqRefl _)).eqTrans
      ((GaussianInverseBinomialRows.negative_product (radiusPoint a b) (radiusPoint one two)).eqSymm.eqTrans
        (MetricTactics.qnegative_congr (radius_multiply a b one two hb one_le_two)))
  exact step_constant_unit κ (a*one) (b*two) R p half hR
    (by ipra_le! with [hb]) (by ipra_le! with [haR]) (by ipra_le! with [hp])

/-- The case `κ/2 = 0`: the step constant is one. -/
theorem step_constant_unit_zero (κ K : PTm n)
    (hzero : Γ ⊢[PRAAx] qmul κ LogDerivGermOverlap.half ≐ GaussianRationalHorner.qzero) :
    Γ ⊢[PRAAx] bounded (stepConstant κ K) one one := by
  unfold stepConstant
  exact bound_congr ((GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) hzero).eqTrans
    (GaussianGammaCanonicalTailExponential.scalar_zero_point K)).eqSymm (.eqRefl _) (.eqRefl _)
    (qone_bounded (Γ := Γ))

/-! ### The constants of the anchor family with `L = 1` -/

/-- `|lam0·st^t| ≤ Λ0` for every `t`, if `|lam0| ≤ Λ0` and `|st| ≤ 1`. -/
theorem schedule_scalar_unit (lam0 st Λ0 t : PTm n)
    (h0 : Γ ⊢[PRAAx] bounded lam0 Λ0 one) (hst : Γ ⊢[PRAAx] bounded st one one) :
    Γ ⊢[PRAAx] bounded (qmul lam0 (power st t)) Λ0 one :=
  schedule_scalar_bound lam0 st Λ0 one t Λ0 t (le_refl one) h0 hst (le_refl t)
    (le_congr ((congrMul (.eqRefl Λ0) (pw_base_one t)).eqTrans (Common.mul_one_right Λ0)).eqSymm
      (.eqRefl _) (le_refl Λ0))

#print axioms cancel_lower
#print axioms exponential_lower
#print axioms exponential_unit
#print axioms step_constant_unit
#print axioms step_constant_unit_rate
#print axioms step_constant_unit_zero
#print axioms schedule_scalar_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScheduleGuardsUnit
