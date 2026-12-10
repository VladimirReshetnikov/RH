import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsUnit
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianScalarExponentialAxis
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSumAxis
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianRealNameExponentialUnitReflection

/-!
# The step constant of the anchor factor is a positive real with an explicit lower bound

Notation of `ScheduleGuardsUnit`: `y = A/B` (`radiusPoint A B`), `E_K(q) = scalarSum q K`,
`K = anchorDegree R p`, and the step constant of the anchor family is
`stepConstant κ K = E_K(κ/2)` with `κ/2 = −y` (hypothesis `hneg`). The anchor value of the stage
`t` is `lam0·st^t` (`AnchorMixedScalars`), and the positivity argument divides by it
(`PositivityBoundAbstract.positivity_upper`: `lamPos`, `lamLower`). Here the step constant is shown
to be a nonnegative real (`GaussianPositiveRealArithmetic.positive`: zero imaginary part and
nonnegative real numerator) with a lower bound of its norm.

The argument, for `1 ≤ R`, `1 ≤ B`, `A ≤ R·B`:

* `E_K(−y)` is real (`GaussianScalarExponentialAxis.scalar_sum_axis`);
* `|E_K(−y)·E_K(y) − 1| ≤ 2^(−p)` (`actual_scalar_product_dyadic` and `E_K(0) = 1`), hence
  `|E_K(−y)·E_K(y)| ≥ (2^p − 1)/2^p`;
* `|E_K(y)| ≤ 3^R` (`AnchorGermTable.exponential_cap`), hence
  `|E_K(−y)| ≥ (2^p − 1)/(2^p·3^R)`;
* if `E_K(−y)` were a negative real, `−E_K(−y)·E_K(y)` would be a nonnegative real, so
  `|1 − E_K(−y)·E_K(y)| ≥ 1`, against `2^(−p) < 1` (`1 ≤ p`).

## Results

* `inverse_product_near`: `|E_K(−A/B)·E_K(A/B) − 1| ≤ 1/2^p`;
* `negative_exponential_lower`: **`|E_K(−A/B)| ≥ (2^p − 1)/(2^p·3^R)`**;
* `negative_exponential_lower_half`: `|E_K(−A/B)| ≥ 1/(2·3^R)` for `1 ≤ p`;
* `negative_exponential_positive`: **`E_K(−A/B)` is a nonnegative real** for `1 ≤ p`;
* `step_constant_positive`, `step_constant_lower`, `step_constant_lower_half`: the same for
  `stepConstant κ (anchorDegree R p)` when `κ/2 = −A/B` as codes.

The numerator `2^p − 1` is the term `monus (pw two p) one`.

Not proved here: that the rate `κ/2` is the code of a negative rational (`hneg`) and the order
relations `1 ≤ R`, `1 ≤ B`, `A ≤ R·B`, `1 ≤ p` are hypotheses. The cap `3^R` of `E_K(A/B)` is the
uniform cap of `AnchorGermTable.exponential_cap`; no sharper cap of the positive-axis sum is
derived. For `κ` with a nonzero imaginary part nothing is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorScalarStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalHorner (qadd qmul canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub squaredTolerance
  squared_tolerance_represents comparison_to_cleared comparison_of_cleared)
open GaussianRationalReciprocal (power qone bounded_negative)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply
  positive_one positive_inverse_factorial)
open RationalGaussianEmbedding (axis subst_axis axis_congr axis_one axis_multiply axis_negative)
open GaussianScalarExponentialAxis (power_axis scalar_sum_axis)
open GaussianRationalLowerOrder (lower_mono lower_upper_order)
open AnchorGermOverlap (stepConstant anchorDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The product `E_K(−y)·E_K(y)` is near one -/

/-- `|E_K(−A/B)·E_K(A/B) − 1| ≤ 1/2^p` for `K = anchorDegree R p` and `A/B ≤ R`. -/
theorem inverse_product_near (A B R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hB : Γ ⊢[PRAAx] le one B) (hAR : Γ ⊢[PRAAx] le A (R*B)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (scalarSum (qnegative (radiusPoint A B)) (anchorDegree R p))
      (scalarSum (radiusPoint A B) (anchorDegree R p))) qone one (pw two p) := by
  have hy := bounded_radius_mono _ A B R one hB (le_refl one)
    (le_congr (Common.mul_one_right' A) (.eqRefl _) hAR) (radius_bounded A B hB)
  have prod := GaussianScalarExponentialProductTail.actual_scalar_product_dyadic (Γ := Γ)
    (radiusPoint A B) (qnegative (radiusPoint A B)) R p hR hy
    (bounded_negative _ R one (le_refl one) hy)
  have zero : Γ ⊢[PRAAx] scalarSum (qadd (radiusPoint A B) (qnegative (radiusPoint A B)))
      (GaussianScalarExponentialProductTail.rectangleCutoff R p) ≐ qone :=
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _)
      (GaussianCoefficientNormOrder.qsub_self (radiusPoint A B))).eqTrans
      (GaussianGammaCanonicalTailExponential.scalar_zero_point _)
  exact distance_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _) zero (.eqRefl _)
    (.eqRefl _) prod

/-! ### The lower bound -/

/-- **`|E_K(−A/B)| ≥ (2^p − 1)/(2^p·3^R)`** for `K = anchorDegree R p`, `1 ≤ B, R`, `A ≤ R·B`. -/
theorem negative_exponential_lower (A B R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hB : Γ ⊢[PRAAx] le one B) (hAR : Γ ⊢[PRAAx] le A (R*B)) :
    Γ ⊢[PRAAx] lower (scalarSum (qnegative (radiusPoint A B)) (anchorDegree R p))
      (monus (pw two p) one) (pw two p*pw (num 3) R) := by
  have hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  have h3 : Γ ⊢[PRAAx] le one (pw (num 3) R) := pw_one_le (by ipra_pos) R
  have hy := bounded_radius_mono _ A B R one hB (le_refl one)
    (le_congr (Common.mul_one_right' A) (.eqRefl _) hAR) (radius_bounded A B hB)
  have low := GaussianRationalLowerPerturbation.lower_near_unit _ one (pw two p) hP hP
    (inverse_product_near A B R p hR hB hAR)
  exact lower_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (GaussianRationalLowerPerturbation.fractional_factor_lower _ _ _ _ (pw (num 3) R) one hP h3
      (le_refl one) low (AnchorGermTable.exponential_cap _ R (anchorDegree R p) hy))

/-- `2 ≤ 2^p` for `1 ≤ p`. -/
theorem two_le_power (p : PTm n) (hp : Γ ⊢[PRAAx] le one p) : Γ ⊢[PRAAx] le two (pw two p) :=
  le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)

/-- `|E_K(−A/B)| ≥ 1/(2·3^R)` for `1 ≤ p`. -/
theorem negative_exponential_lower_half (A B R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hB : Γ ⊢[PRAAx] le one B) (hAR : Γ ⊢[PRAAx] le A (R*B)) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lower (scalarSum (qnegative (radiusPoint A B)) (anchorDegree R p))
      one (two*pw (num 3) R) := by
  have hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  have h3 : Γ ⊢[PRAAx] le one (pw (num 3) R) := pw_one_le (by ipra_pos) R
  have h2 := two_le_power p hp
  have e := eq_add_of_le hP
  refine lower_mono _ _ _ _ _ (positive_product _ _ hP h3)
    (positive_product _ _ Common.one_le_two h3) ?_ (negative_exponential_lower A B R p hR hB hAR)
  have m : Γ ⊢[PRAAx] le (pw two p) (monus (pw two p) one*two) := by
    ipra_le! with [h2, e]
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (pw (num 3) R) m)

/-! ### The sign -/

/-- **`E_K(−A/B)` is a nonnegative real** for `K = anchorDegree R p`, `1 ≤ B, R`, `A ≤ R·B`,
`1 ≤ p`. -/
theorem negative_exponential_positive (A B R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hB : Γ ⊢[PRAAx] le one B) (hAR : Γ ⊢[PRAAx] le A (R*B)) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] positive (scalarSum (qnegative (radiusPoint A B)) (anchorDegree R p)) := by
  have hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  have hy := GaussianPositiveExponentialTermBound.actual_positive_fraction (Γ := Γ) A B hB
  have hplus := GaussianPositiveExponentialProduct.positive_scalar_sum _ (anchorDegree R p) hy
  have ax := scalar_sum_axis _ (anchorDegree R p) (axis_negative _ hy.andE₁)
  have near := inverse_product_near A B R p hR hB hAR
  refine .orE (GaussianRealNameExponentialUnitReflection.real_sign_cases _ ax) Prf.hyp0 ?_
  -- the negative case: `−E_K(−y)·E_K(y)` is a nonnegative real, so `|1 − E_K(−y)·E_K(y)| ≥ 1`
  let Em := scalarSum (qnegative (radiusPoint A B)) (anchorDegree R p)
  let Ep := scalarSum (radiusPoint A B) (anchorDegree R p)
  let Δ := positive (qnegative Em) :: Γ
  have hN : Δ ⊢[PRAAx] positive (qnegative (qmul Em Ep)) :=
    positive_congr (GaussianInverseBinomialRows.negative_product Em Ep).eqSymm
      (positive_multiply _ _ Prf.hyp0 hplus.wk)
  have h1 : Δ ⊢[PRAAx] positive (qsub qone (qmul Em Ep)) := positive_add qone _ positive_one hN
  have ord : Δ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (radiusPoint (one : PTm n) one))
      (fstT (qsub qone (qmul Em Ep))) :=
    RationalArgmin.rationalLE_congr (.eqRefl _)
      (RationalGaussianRealPart.real_add qone (qnegative (qmul Em Ep))).eqSymm
      (GaussianPositiveExponentialProduct.scalar_le_add (fstT qone) _
        (GaussianRationalSyntheticDivision.qone_canonical).andE₂.andE₁ hN.andE₂)
  have low : Δ ⊢[PRAAx] lower (qsub qone (qmul Em Ep)) one one :=
    GaussianPositiveExponentialTermBound.as_lower_bound _ one one h1
      (GaussianRationalMetric.qsub_canonical _ _) (le_refl one) ord
  have up : Δ ⊢[PRAAx] bounded (qsub qone (qmul Em Ep)) one (pw two p) :=
    distance_symmetric (qmul Em Ep) qone one (pw two p) hP.wk near.wk
  have c := lower_upper_order _ one one one (pw two p) (le_refl one) hP.wk low up
  exact le_lt_absurd _ (le_trans (two_le_power p hp).wk (le_congr (one_mul _) (one_mul _) c))
    (le_refl two)

/-! ### The step constant -/

/-- **`stepConstant κ (anchorDegree R p)` is a nonnegative real** for a negative rational
`κ/2 = −A/B`. -/
theorem step_constant_positive (κ A B R p : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul κ LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (R*B)) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] positive (stepConstant κ (anchorDegree R p)) :=
  positive_congr (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) hneg.eqSymm)
    (negative_exponential_positive A B R p hR hB hAR hp)

/-- **`|stepConstant κ (anchorDegree R p)| ≥ (2^p − 1)/(2^p·3^R)`** for a negative rational
`κ/2 = −A/B`. -/
theorem step_constant_lower (κ A B R p : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul κ LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hAR : Γ ⊢[PRAAx] le A (R*B)) :
    Γ ⊢[PRAAx] lower (stepConstant κ (anchorDegree R p))
      (monus (pw two p) one) (pw two p*pw (num 3) R) :=
  lower_congr (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) hneg.eqSymm)
    (.eqRefl _) (.eqRefl _) (negative_exponential_lower A B R p hR hB hAR)

/-- `|stepConstant κ (anchorDegree R p)| ≥ 1/(2·3^R)` for a negative rational `κ/2 = −A/B` and
`1 ≤ p`. -/
theorem step_constant_lower_half (κ A B R p : PTm n)
    (hneg : Γ ⊢[PRAAx] qmul κ LogDerivGermOverlap.half ≐ qnegative (radiusPoint A B))
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (hAR : Γ ⊢[PRAAx] le A (R*B)) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lower (stepConstant κ (anchorDegree R p)) one (two*pw (num 3) R) :=
  lower_congr (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) hneg.eqSymm)
    (.eqRefl _) (.eqRefl _) (negative_exponential_lower_half A B R p hR hB hAR hp)

#print axioms inverse_product_near
#print axioms negative_exponential_lower
#print axioms negative_exponential_lower_half
#print axioms negative_exponential_positive
#print axioms step_constant_positive
#print axioms step_constant_lower
#print axioms step_constant_lower_half

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorScalarStep
