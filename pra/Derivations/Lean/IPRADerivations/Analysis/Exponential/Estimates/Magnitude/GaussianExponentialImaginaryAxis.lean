import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Foundations.PowerTactics

/-!
# The truncated exponential on the imaginary axis is almost unimodular

Notation: `E_K(z) = scalarSum z K = ∑_{j ≤ K} z^j/j!`, `conj = GaussianRationalConjugation.point`,
`K(R,p) = GaussianScalarExponentialProductTail.rectangleCutoff R p` (the degree at which the
addition law holds with error `2^-p` on `|u|, |v| ≤ R`), `bounded q A B`: `|q| ≤ A/B`.

A point `z` is called purely imaginary when its conjugate is its negative:

  `imaginary z := conj z ≐ −z`     (as codes; `−z = qnegative z`).

The coefficients `1/j!` are real, so `E_K(conj z) = conj (E_K(z))`
(`GaussianRationalConjugation.point_scalar_sum`). For a purely imaginary `z` this gives
`E_K(−z) = conj (E_K(z))`, hence `E_K(z)·E_K(−z) = E_K(z)·conj (E_K(z))`, of modulus `|E_K(z)|²`.
The addition law with errors and `E_K(0) = 1` give `|E_K(z)·E_K(−z)| ≤ 1 + 2^-p`.

## Results

* `conjugate_modulus`: `|w·conj w| ≤ A/B` and `A·D² ≤ C²·B` give `|w| ≤ C/D` (the square root step:
  `|w·conj w| = |w|²`);
* `opposite_product`: `|E_K(z)·E_K(−z)| ≤ (2^p+1)/2^p` for `K = K(R,p)`, `1 ≤ R`, `|z| ≤ R`
  (every Gaussian rational `z`; `ScheduleGuardsUnit.inverse_product` is the case of a positive
  rational);
* `conjugate_exponential`: `E_K(−z) ≐ conj (E_K(z))` for a purely imaginary `z`, every `K`;
* `imaginary_axis_square`: **`|E_K(z)·conj (E_K(z))| ≤ (2^p+1)/2^p`**, that is
  `|E_K(z)|² ≤ 1 + 2^-p`, for a purely imaginary `z`, `|z| ≤ R`, `K = K(R,p)`;
* `imaginary_axis_modulus`: **`|E_K(z)| ≤ (2^p+1)/2^p`** under the same hypotheses (weaker than
  the previous item by the square root: `√(1+ε) ≤ 1+ε`);
* `imaginary_axis_power`: `|E_K(z)^t| ≤ (2^p+1)^t/(2^p)^t`;
* `imaginary_of_code`: the point `ofGaussian (code 0 b) E` (the number `i·b/E`, `b` an integer
  term, `1 ≤ E`) is purely imaginary; in particular the imaginary unit `ofGaussian (code 0 1) 1`;
* `imaginary_congr`, `fixed_of_axis`, `imaginary_real_multiple`, `imaginary_axis_multiple`,
  `imaginary_negative`: the predicate is stable under code equality, under multiplication by a
  point fixed by conjugation, under multiplication by any point of the real axis
  (`RationalGaussianEmbedding.axis r`, canonical or not) and under negation;
* `absorb_one`: `z·(1·w) ≐ z·w` for arbitrary (not necessarily canonical) codes.

Not proved here: that a given point is purely imaginary is the hypothesis `imaginary z`. It is
derived only for the explicit codes of `imaginary_of_code` and their real multiples, not from a
statement about the real coordinate `fstT z` of an arbitrary code. No lower bound
`|E_K(z)| ≥ 1 − 2^-p` is derived. For `z` with a nonzero real part nothing is proved.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianExponentialImaginaryAxis

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalConjugation (point point_congr point_mul point_negative point_scalar_sum
  point_represents)
open GaussianRationalHorner (qadd qmul canonical positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMetric (bounded qnegative qsub bounded_to_cleared bounded_of_cleared)
open GaussianRationalReciprocal (power conjugate bound_congr bounded_sum bounded_negative bounded_power
  qone_bounded norm_conjugate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianScalarExponentialProductTail (rectangleCutoff actual_scalar_product_dyadic)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open ComplexLogarithmRemainder (normSq mul normSq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The square root step -/

/-- `|w·conj w| ≤ A/B` and `A·D² ≤ C²·B` give `|w| ≤ C/D`. -/
theorem conjugate_modulus (w A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hrad : Γ ⊢[PRAAx] le (A*(D*D)) ((C*C)*B))
    (h : Γ ⊢[PRAAx] bounded (qmul w (point w)) A B) : Γ ⊢[PRAAx] bounded w C D := by
  let a := rawGaussian w
  let E := rawDen w
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive w
  have rep := GaussianRationalHorner.qmul_represents w (point w) a (conjugate a) E E hE hE
    (raw_represents w) (point_represents w a E hE (raw_represents w))
  have cleared := bounded_to_cleared _ _ (E*E) A B (positive_product E E hE hE) hB rep h
  have norm : Γ ⊢[PRAAx] normSq (mul a (conjugate a)) ≐ normSq a*normSq a :=
    (normSq_mul a (conjugate a)).eqTrans (congrMul (.eqRefl _) (norm_conjugate a))
  have root : Γ ⊢[PRAAx] le (B*normSq a) (A*(E*E)) :=
    Common.le_of_sq_le (le_congr ((congrMul (.eqRefl _) norm).eqTrans (by ipra_ring)) (by ipra_ring) cleared)
  refine bounded_of_cleared w a E C D hE hD (raw_represents w) ?_
  refine RationalValueBounds.positive_cancel hB ?_
  have first : Γ ⊢[PRAAx] le (B*((D*D)*normSq a)) ((A*(D*D))*(E*E)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (D*D) root)
  have second : Γ ⊢[PRAAx] le ((A*(D*D))*(E*E)) (B*((C*C)*(E*E))) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (E*E) hrad)
  exact le_trans first second

/-! ### The product `E_K(z)·E_K(−z)` -/

/-- `|E_K(z)·E_K(−z)| ≤ (2^p+1)/2^p` for `K = rectangleCutoff R p` and `|z| ≤ R`. -/
theorem opposite_product (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (qmul (scalarSum z (rectangleCutoff R p))
      (scalarSum (qnegative z) (rectangleCutoff R p))) (pw two p+one) (pw two p) := by
  have prod := actual_scalar_product_dyadic (Γ := Γ) z (qnegative z) R p hR hz
    (bounded_negative _ R one (le_refl one) hz)
  have zero : Γ ⊢[PRAAx] scalarSum (qadd z (qnegative z)) (rectangleCutoff R p) ≐
      GaussianRationalReciprocal.qone :=
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _)
      (GaussianCoefficientNormOrder.qsub_self z)).eqTrans
      (GaussianGammaCanonicalTailExponential.scalar_zero_point _)
  have sum := bounded_sum _ _ one one one (pw two p) (le_refl one) (pw_one_le Common.one_le_two p)
    (qone_bounded (Γ := Γ))
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) zero (.eqRefl _) (.eqRefl _) prod)
  exact bound_congr
    (GaussianRationalLinearProduct.add_sub_right _ _ (GaussianRationalHorner.qmul_canonical _ _))
    (by ipra_ring : Γ ⊢[PRAAx] one*pw two p+one*one ≐ pw two p+one)
    (by ipra_ring : Γ ⊢[PRAAx] one*pw two p ≐ pw two p) sum

/-! ### Purely imaginary points -/

/-- `z` is purely imaginary: its conjugate is its negative. -/
def imaginary (z : PTm n) : Fm PTm n := point z ≐ qnegative z

ipra_subst imaginary

theorem imaginary_congr {z w : PTm n} (e : Γ ⊢[PRAAx] z ≐ w) (h : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] imaginary w :=
  (point_congr e.eqSymm).eqTrans
    (Prf.eqTrans h (MetricTactics.qnegative_congr e))

/-- A canonical point of the real axis is fixed by conjugation. -/
theorem fixed_of_axis (r : PTm n) (hc : Γ ⊢[PRAAx] canonical r)
    (hr : Γ ⊢[PRAAx] RationalGaussianEmbedding.axis r) : Γ ⊢[PRAAx] point r ≐ r :=
  let e := RationalGaussianEmbedding.canonical_axis_roundtrip r hc hr
  (point_congr e.eqSymm).eqTrans ((GaussianRationalConjugation.point_embed _).eqTrans e)

/-- A purely imaginary point times a point fixed by conjugation is purely imaginary. -/
theorem imaginary_real_multiple (z r : PTm n) (hz : Γ ⊢[PRAAx] imaginary z)
    (hr : Γ ⊢[PRAAx] point r ≐ r) : Γ ⊢[PRAAx] imaginary (qmul z r) :=
  (point_mul z r).eqTrans ((qmul_congr hz hr).eqTrans
    (GaussianInverseBinomialRows.negative_product z r).eqSymm)

/-- `z·(1·w) ≐ z·w`, for arbitrary codes. -/
theorem absorb_one (z w : PTm n) :
    Γ ⊢[PRAAx] qmul z (qmul GaussianRationalSyntheticDivision.qone w) ≐ qmul z w :=
  (qmul_commutative z (qmul GaussianRationalSyntheticDivision.qone w)).eqTrans
    ((qmul_associative GaussianRationalSyntheticDivision.qone w z).eqTrans
      ((qmul_commutative GaussianRationalSyntheticDivision.qone (qmul w z)).eqTrans
        ((qmul_one_right (qmul w z) (GaussianRationalHorner.qmul_canonical w z)).eqTrans
          (qmul_commutative w z))))

/-- A purely imaginary point times a point of the real axis is purely imaginary. -/
theorem imaginary_axis_multiple (z r : PTm n) (hz : Γ ⊢[PRAAx] imaginary z)
    (hr : Γ ⊢[PRAAx] RationalGaussianEmbedding.axis r) : Γ ⊢[PRAAx] imaginary (qmul z r) :=
  let r' := qmul GaussianRationalSyntheticDivision.qone r
  let ax : Γ ⊢[PRAAx] RationalGaussianEmbedding.axis r' :=
    RationalGaussianEmbedding.axis_congr
      (RationalGaussianEmbedding.axis_multiply_representation _ r
        GaussianPositiveRealArithmetic.positive_one.andE₁ hr).eqSymm
      (RationalGaussianEmbedding.embed_axis _)
  imaginary_congr (absorb_one z r)
    (imaginary_real_multiple z r' hz
      (fixed_of_axis r' (GaussianRationalHorner.qmul_canonical _ r) ax))

/-- The point `i·b/E` is purely imaginary. -/
theorem imaginary_of_code (b : ZT n) (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] imaginary
      (GaussianRationalHorner.ofGaussian (ComplexLogarithmRemainder.code (ZT.ofNat zero) b) E) := by
  let g : PTm n := ComplexLogarithmRemainder.code (ZT.ofNat zero) b
  have rep := GaussianRationalHorner.ofGaussian_represents (Γ := Γ) g E hE
  have native : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (conjugate g) (ComplexLogarithmRemainder.neg g) := by
    apply GaussianRootAlgebra.equal_of_values
    · rw [GaussianRationalReciprocal.re_conjugate, GaussianRootAlgebra.re_neg,
        ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat, Q.mk_zero, map_zero, neg_zero]
    · rw [GaussianRationalReciprocal.im_conjugate, GaussianRootAlgebra.im_neg]
  exact GaussianRationalHorner.canonical_unique _ _ _ E (GaussianRationalConjugation.point_canonical _)
    (GaussianRationalMetric.qnegative_canonical _) hE
    (GaussianRationalHorner.represents_congr (.eqRefl _) native (.eqRefl _) (point_represents _ g E hE rep))
    (GaussianRationalMetric.qnegative_represents _ g E rep)

/-- The negative of a purely imaginary point is purely imaginary. -/
theorem imaginary_negative (z : PTm n) (hz : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] imaginary (qnegative z) :=
  (point_negative z).eqTrans (MetricTactics.qnegative_congr hz)

/-! ### The exponential of a purely imaginary point -/

/-- `E_K(−z) ≐ conj (E_K(z))` for a purely imaginary `z`. -/
theorem conjugate_exponential (z K : PTm n) (hz : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] scalarSum (qnegative z) K ≐ point (scalarSum z K) :=
  (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) (Prf.eqSymm hz)).eqTrans
    (point_scalar_sum z K).eqSymm

/-- **`|E_K(z)|² ≤ 1 + 2^-p` on the imaginary axis**, as the modulus of `E_K(z)·conj (E_K(z))`. -/
theorem imaginary_axis_square (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] bounded (qmul (scalarSum z (rectangleCutoff R p))
      (point (scalarSum z (rectangleCutoff R p)))) (pw two p+one) (pw two p) :=
  bound_congr (qmul_congr (.eqRefl _) (conjugate_exponential z _ himag)) (.eqRefl _) (.eqRefl _)
    (opposite_product z R p hR hz)

/-- **`|E_K(z)| ≤ 1 + 2^-p` on the imaginary axis**, `K = rectangleCutoff R p`, `|z| ≤ R`. -/
theorem imaginary_axis_modulus (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] bounded (scalarSum z (rectangleCutoff R p)) (pw two p+one) (pw two p) :=
  let hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  conjugate_modulus _ (pw two p+one) (pw two p) (pw two p+one) (pw two p) hP hP
    (by ipra_le!) (imaginary_axis_square z R p hR hz himag)

/-- `|E_K(z)^t| ≤ (2^p+1)^t/(2^p)^t` on the imaginary axis. -/
theorem imaginary_axis_power (z R p t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] bounded (power (scalarSum z (rectangleCutoff R p)) t)
      (pw (pw two p+one) t) (pw (pw two p) t) :=
  bounded_power _ _ _ t (pw_one_le Common.one_le_two p) (imaginary_axis_modulus z R p hR hz himag)

#print axioms conjugate_modulus
#print axioms opposite_product
#print axioms imaginary_real_multiple
#print axioms imaginary_axis_multiple
#print axioms imaginary_of_code
#print axioms imaginary_axis_square
#print axioms imaginary_axis_modulus
#print axioms imaginary_axis_power

end LeanProofs.IPRA.Analysis.GaussianExponentialImaginaryAxis
