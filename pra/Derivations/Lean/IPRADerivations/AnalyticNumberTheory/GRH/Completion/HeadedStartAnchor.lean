import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialRationalRadiusTail
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Foundations.FiniteSetCoproducts

/-!
The anchor at the first overlap of the headed continuation. The stage-zero
constant is computed from the normalized initial exponential sample. The
first stage's literal anchor, with its own continued degree, is compared
with a single exponential on the old chart.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum factorial_positive)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalReciprocal (bounded_product_one_left)
open GaussianScalarExponentialProductTail (actual_scalar_product_dyadic rectangleCutoff)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart-zero normalization factor, with real initial exponent `f`. -/
def initialScalar (scale f R p : PTm n) : PTm n :=
  qmul scale (scalarSum f (rectangleCutoff R p))

ipra_subst initialScalar [GaussianRationalHorner.subst_qmul,
  GaussianRationalPolynomialExponential.subst_scalarSum, rectangleCutoff,
  GaussianScalarExponentialProductTail.reserve, GaussianScalarExponentialProductTail.growthExponent]

private theorem scalar_sum_at_degree (q R p d : PTm n)
    (hR : Γ ⊢[PRAAx] bounded q R one)
    (hcut : Γ ⊢[PRAAx] le (two*R) (succ (succ d)))
    (degree : Γ ⊢[PRAAx] le d (rectangleCutoff R p))
    (pay : Γ ⊢[PRAAx] le (two*pw R (succ d)*unit p) (fact (succ d))) :
    Γ ⊢[PRAAx] distanceBounded
      (scalarSum q d) (scalarSum q (rectangleCutoff R p)) one (unit p) := by
  let K := rectangleCutoff R p
  let j := monus K d
  have lens : Γ ⊢[PRAAx] (succ d+j) ≐ succ K :=
    (by ipra_ring : Γ ⊢[PRAAx] succ d+j ≐ succ (d+j)).eqTrans
      (congrSucc (LeanProofs.IPRA.Foundations.FiniteSetCoproducts.add_monus_of_le degree))
  have eq : Γ ⊢[PRAAx] GaussianRationalExponentialTail.scalarPrefix q (succ d+j) ≐ scalarSum q K :=
    GaussianRationalFiniteSum.sum_index_congr scalarBody lens (.eqRefl _)
  have cut : Γ ⊢[PRAAx] le (two*R) (one*succ (succ d)) :=
    le_congr (.eqRefl _) (by ipra_ring) hcut
  have t := GaussianExponentialRationalRadiusTail.finite_remainder q R one (succ d) j
    (le_refl one) hR cut
  have denom : Γ ⊢[PRAAx] pw one (succ d)*fact (succ d) ≐ fact (succ d) :=
    (congrMul (LeanProofs.IPRA.pw_base_one _) (.eqRefl _)).eqTrans (by ipra_ring)
  have pos := factorial_positive (Γ := Γ) (succ d)
  exact distance_symmetric _ _ _ _ (unit_positive p) <|
    distance_radius_mono _ _ _ _ _ _ pos (unit_positive p)
      (le_congr (.eqRefl _) (by ipra_ring) pay)
      (distance_congr eq (.eqRefl _) (.eqRefl _) denom t)

/-- Fixed degrees for the initial and step samples, and an independent
degree on the stage-one germ. The affine exponent is formed as one exact sum. -/
theorem first_anchor_value (scale f step arg R p d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hscale : Γ ⊢[PRAAx] bounded scale one one)
    (hinit : Γ ⊢[PRAAx] bounded (initialScalar scale f R p) (pw (num 3) R) one)
    (hstepExp : Γ ⊢[PRAAx] bounded (scalarSum step (rectangleCutoff R p)) (pw (num 3) R) one)
    (hf : Γ ⊢[PRAAx] bounded f R one) (hstep : Γ ⊢[PRAAx] bounded step R one)
    (harg : Γ ⊢[PRAAx] bounded arg R one)
    (hsum : Γ ⊢[PRAAx] bounded (qadd step arg) R one)
    (hcut : Γ ⊢[PRAAx] le (two*R) (succ (succ d)))
    (degree : Γ ⊢[PRAAx] le d (rectangleCutoff R p))
    (pay : Γ ⊢[PRAAx] le (two*pw R (succ d)*unit p) (fact (succ d))) :
    let K := rectangleCutoff R p
    let lam := qmul (initialScalar scale f R p) (scalarSum step K)
    let B := pw (num 3) R
    Γ ⊢[PRAAx] distanceBounded (qmul lam (scalarSum arg d))
      (qmul scale (scalarSum (qadd f (qadd step arg)) K)) (B*B+B+one) (unit p) := by
  intro K lam B
  let den := unit p
  let v1 := scalarSum arg K
  let v2 := scalarSum (qadd step arg) K
  let w0 := scalarSum (qadd f (qadd step arg)) K
  have hDen := unit_positive (Γ := Γ) p
  have lcap : Γ ⊢[PRAAx] bounded lam (B*B) one :=
    bounded_product_one_left (le_refl one) hinit hstepExp
  have shorter := distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) <|
    distance_mul_left_one hDen lcap (scalar_sum_at_degree arg R p d harg hcut degree pay)
  have shift := distance_mul_left_one hDen hinit (actual_scalar_product_dyadic step arg R p hR hstep harg)
  have scaledShift : Γ ⊢[PRAAx] distanceBounded (qmul lam v1) (qmul (initialScalar scale f R p) v2) B den :=
    distance_congr (qmul_associative _ _ _).eqSymm (.eqRefl _) (by ipra_ring) (.eqRefl _) shift
  have sum := GaussianRationalRoundedPower.multiply_distance_bound scale _ _ one den hDen hscale
    (actual_scalar_product_dyadic f (qadd step arg) R p hR hf hsum)
  have factor : Γ ⊢[PRAAx] distanceBounded (qmul (initialScalar scale f R p) v2) (qmul scale w0) one den :=
    distance_congr (qmul_associative _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) sum
  exact distance_triangle_same _ _ _ _ _ _ hDen (distance_triangle_same _ _ _ _ _ _ hDen shorter scaledShift) factor

/-- The chosen initial scalar is a nonnegative real and inherits the positive
lower bound of the normalization, since its initial exponential has constant
term one and every other term is nonnegative. -/
theorem initial_scalar_sign (scale f R p D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hscale : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.positive scale)
    (scaleLower : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower scale one D)
    (hf : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.positive f) :
    Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.positive (initialScalar scale f R p) ⋏
      GaussianRationalLowerBounds.lower (initialScalar scale f R p) one D := by
  let K := rectangleCutoff R p
  have pos := GaussianPositiveExponentialProduct.positive_scalar_sum f K hf
  have expLower : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (scalarSum f K) one one :=
    GaussianPositiveExponentialTermBound.as_lower_bound _ _ _ pos
      (GaussianRationalFiniteSum.sum_canonical scalarBody (succ K) f) (le_refl one)
      (RationalArgmin.rationalLE_congr
        (congrFst ((GaussianScalarExponentialDiagonal.coefficient_zero (Γ := Γ) f).eqTrans
          (GaussianDominantPairAlgebra.radius_one (Γ := Γ)).eqSymm)) (.eqRefl _)
        (GaussianPositiveExponentialTermBound.original_term_le f zero K hf (zero_le K)))
  exact .andI (GaussianPositiveRealArithmetic.positive_multiply _ _ hscale pos)
    (GaussianRationalLowerBounds.lower_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (GaussianRationalLowerBounds.product_lower _ _ _ _ _ _ hD (le_refl one) scaleLower expLower))

/-- At the same spectral point the initial exponent and the local exponent
add to the exponent of the anchored power. The logarithm sample is shared. -/
theorem affine_exponent (σ μ ℓ z : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul σ ℓ) (qmul (qmul μ ℓ) z) ≐ qmul (qadd σ (qmul μ z)) ℓ := by
  have rate : Γ ⊢[PRAAx] qmul (qmul μ ℓ) z ≐ qmul ℓ (qmul μ z) :=
    (qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _)
  exact (qadd_congr (qmul_commutative _ _) rate).eqTrans
    ((qmul_add _ _ _).eqSymm.eqTrans (qmul_commutative _ _))

#print axioms first_anchor_value
#print axioms affine_exponent
#print axioms initial_scalar_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadedStartAnchor
