import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialImaginaryAxis
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-!
# The truncated exponential on the imaginary axis has modulus at least `1 − 2^-p`

Notation of `GaussianExponentialImaginaryAxis`: `E_K(z) = scalarSum z K = ∑_{j ≤ K} z^j/j!`,
`conj = GaussianRationalConjugation.point`, `K(R,p) = rectangleCutoff R p`,
`imaginary z := conj z ≐ −z`, `bounded q A B`: `|q| ≤ A/B`, `distanceBounded q r A B`:
`|q − r| ≤ A/B`, `lower q A B`: `|q| ≥ A/B` (`GaussianRationalLowerBounds.lower`).

For a purely imaginary `z` the conjugate of `E_K(z)` is `E_K(−z)`, and the addition law with
errors gives `|E_K(z)·E_K(−z) − E_K(0)| ≤ 2^-p`, `E_K(0) = 1`. Hence `|E_K(z)|² ≥ 1 − 2^-p`, and
the square root step `√(1 − ε) ≥ 1 − ε` gives the lower bound of the modulus.

## Results

* `conjugate_modulus_lower`: `|w·conj w| ≥ A/B` and `C²·B ≤ A·D²` give `|w| ≥ C/D` (the square
  root step for lower bounds; the counterpart of
  `GaussianExponentialImaginaryAxis.conjugate_modulus`);
* `opposite_product_near`: `|E_K(z)·E_K(−z) − 1| ≤ 1/2^p` for `K = K(R,p)`, `1 ≤ R`, `|z| ≤ R`
  (every Gaussian rational `z`; `AnchorScalarStep.inverse_product_near` is the case of a positive
  rational);
* `imaginary_axis_square_near`: **`|E_K(z)·conj (E_K(z)) − 1| ≤ 1/2^p`** for a purely imaginary
  `z`, `|z| ≤ R`, `K = K(R,p)`;
* `imaginary_axis_square_lower`: `|E_K(z)·conj (E_K(z))| ≥ (2^p − 1)/2^p`;
* `imaginary_axis_lower`: **`|E_K(z)| ≥ (2^p − 1)/2^p`** under the same hypotheses;
* `imaginary_axis_lower_half`: `|E_K(z)| ≥ 1/2` for `1 ≤ p`;
* `imaginary_axis_power_lower`: `|E_K(z)^t| ≥ (2^p − 1)^t/(2^p)^t`.

The numerator `2^p − 1` is the term `monus (pw two p) one`. For `p = 0` the lower bounds are the
trivial `|·| ≥ 0`; no hypothesis `1 ≤ p` is needed for them.

The constant is obtained by the square root step, not by dividing the lower bound of the product
by the upper bound `(2^p+1)/2^p` of the conjugate factor (that division would give the weaker
`(2^p − 1)/(2^p + 1)`).

Not proved here: that a given point is purely imaginary is the hypothesis `imaginary z`; `1 ≤ R`
and `|z| ≤ R` are hypotheses. For `z` with a nonzero real part only `opposite_product_near` is
proved.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianExponentialImaginaryAxisLower

open_ipra
open GaussianExponentialImaginaryAxis (imaginary conjugate_exponential)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalReciprocal (power qone conjugate bounded_negative norm_conjugate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower lower_from_representation lower_to_cleared)
open GaussianRationalLowerOrder (lower_mono power_lower)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianScalarExponentialProductTail (rectangleCutoff actual_scalar_product_dyadic)
open ComplexLogarithmRemainder (normSq mul normSq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The square root step for lower bounds -/

/-- `|w·conj w| ≥ A/B` and `C²·B ≤ A·D²` give `|w| ≥ C/D`. -/
theorem conjugate_modulus_lower (w A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hD : Γ ⊢[PRAAx] le one D) (hrad : Γ ⊢[PRAAx] le ((C*C)*B) (A*(D*D)))
    (h : Γ ⊢[PRAAx] lower (qmul w (point w)) A B) : Γ ⊢[PRAAx] lower w C D := by
  let a := rawGaussian w
  let E := rawDen w
  have hE : Γ ⊢[PRAAx] le one E := raw_den_positive w
  have rep := GaussianRationalHorner.qmul_represents w (point w) a (conjugate a) E E hE hE
    (raw_represents w) (point_represents w a E hE (raw_represents w))
  have cleared := lower_to_cleared _ _ (E*E) A B (positive_product E E hE hE) hB rep h
  have norm : Γ ⊢[PRAAx] normSq (mul a (conjugate a)) ≐ normSq a*normSq a :=
    (normSq_mul a (conjugate a)).eqTrans (congrMul (.eqRefl _) (norm_conjugate a))
  have root : Γ ⊢[PRAAx] le (A*(E*E)) (B*normSq a) :=
    Common.le_of_sq_le (le_congr (by ipra_ring)
      ((congrMul (.eqRefl _) norm).eqTrans (by ipra_ring)) cleared)
  refine lower_from_representation w a E C D hE hD (raw_represents w) ?_
  refine RationalValueBounds.positive_cancel hB ?_
  have first : Γ ⊢[PRAAx] le (B*(C*C*(E*E))) ((D*D)*(A*(E*E))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (E*E) hrad)
  have second : Γ ⊢[PRAAx] le ((D*D)*(A*(E*E))) (B*(D*D*normSq a)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (D*D) root)
  exact le_trans first second

/-! ### The product `E_K(z)·E_K(−z)` is near one -/

/-- `|E_K(z)·E_K(−z) − 1| ≤ 1/2^p` for `K = rectangleCutoff R p` and `|z| ≤ R`. -/
theorem opposite_product_near (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (scalarSum z (rectangleCutoff R p))
      (scalarSum (qnegative z) (rectangleCutoff R p))) qone one (pw two p) := by
  have prod := actual_scalar_product_dyadic (Γ := Γ) z (qnegative z) R p hR hz
    (bounded_negative _ R one (le_refl one) hz)
  have zero : Γ ⊢[PRAAx] scalarSum (qadd z (qnegative z)) (rectangleCutoff R p) ≐ qone :=
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _)
      (GaussianCoefficientNormOrder.qsub_self z)).eqTrans
      (GaussianGammaCanonicalTailExponential.scalar_zero_point _)
  exact distance_congr (.eqRefl _) zero (.eqRefl _) (.eqRefl _) prod

/-- **`|E_K(z)·conj (E_K(z)) − 1| ≤ 1/2^p` on the imaginary axis**, `K = rectangleCutoff R p`,
`|z| ≤ R`. -/
theorem imaginary_axis_square_near (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] distanceBounded (qmul (scalarSum z (rectangleCutoff R p))
      (point (scalarSum z (rectangleCutoff R p)))) qone one (pw two p) :=
  distance_congr (qmul_congr (.eqRefl _) (conjugate_exponential z _ himag)) (.eqRefl _)
    (.eqRefl _) (.eqRefl _) (opposite_product_near z R p hR hz)

/-! ### The lower bounds -/

/-- `|E_K(z)·conj (E_K(z))| ≥ (2^p − 1)/2^p` on the imaginary axis. -/
theorem imaginary_axis_square_lower (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] lower (qmul (scalarSum z (rectangleCutoff R p))
      (point (scalarSum z (rectangleCutoff R p)))) (monus (pw two p) one) (pw two p) :=
  let hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  GaussianRationalLowerPerturbation.lower_near_unit _ one (pw two p) hP hP
    (imaginary_axis_square_near z R p hR hz himag)

/-- `(M·M)·P ≤ M·(P·P)` for `M = P − 1`, `1 ≤ P`. -/
theorem root_radius (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] le ((monus P one*monus P one)*P) (monus P one*(P*P)) := by
  have m : Γ ⊢[PRAAx] le (monus P one) P := by
    have e := eq_add_of_le hP
    ipra_le! with [e]
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (monus P one*P) m)

/-- **`|E_K(z)| ≥ (2^p − 1)/2^p` on the imaginary axis**, `K = rectangleCutoff R p`, `|z| ≤ R`. -/
theorem imaginary_axis_lower (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] lower (scalarSum z (rectangleCutoff R p)) (monus (pw two p) one) (pw two p) :=
  let hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  conjugate_modulus_lower _ (monus (pw two p) one) (pw two p) (monus (pw two p) one) (pw two p)
    hP hP (root_radius (pw two p) hP) (imaginary_axis_square_lower z R p hR hz himag)

/-- `|E_K(z)| ≥ 1/2` on the imaginary axis for `1 ≤ p`. -/
theorem imaginary_axis_lower_half (z R p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z)
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lower (scalarSum z (rectangleCutoff R p)) one two := by
  have hP : Γ ⊢[PRAAx] le one (pw two p) := pw_one_le Common.one_le_two p
  have h2 : Γ ⊢[PRAAx] le two (pw two p) :=
    le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  have e := eq_add_of_le hP
  refine lower_mono _ _ _ _ _ hP Common.one_le_two ?_ (imaginary_axis_lower z R p hR hz himag)
  ipra_le! with [h2, e]

/-- `|E_K(z)^t| ≥ (2^p − 1)^t/(2^p)^t` on the imaginary axis. -/
theorem imaginary_axis_power_lower (z R p t : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z R one) (himag : Γ ⊢[PRAAx] imaginary z) :
    Γ ⊢[PRAAx] lower (power (scalarSum z (rectangleCutoff R p)) t)
      (pw (monus (pw two p) one) t) (pw (pw two p) t) :=
  power_lower _ _ _ t (pw_one_le Common.one_le_two p) (imaginary_axis_lower z R p hR hz himag)

#print axioms conjugate_modulus_lower
#print axioms opposite_product_near
#print axioms imaginary_axis_square_near
#print axioms imaginary_axis_square_lower
#print axioms imaginary_axis_lower
#print axioms imaginary_axis_lower_half
#print axioms imaginary_axis_power_lower

end LeanProofs.IPRA.Analysis.GaussianExponentialImaginaryAxisLower
