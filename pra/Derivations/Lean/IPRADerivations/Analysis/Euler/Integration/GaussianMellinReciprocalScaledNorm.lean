import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexClockRescale
import IPRADerivations.Analysis.Euler.Integration.GaussianMellinCellNorm
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalCellDominance
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness

/-! Time rescaling for weighted squared norms.
A comparison at reciprocal time and a bound on the sampled Mellin
power contribute separate errors to the resulting cell estimate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMellinReciprocalScaledNorm

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_numerator_norm)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalL1 (nonnegative_of_representation)
open GaussianRationalMetric (bounded qnormSq qnormSq_represents qnormSq_canonical)
open GaussianRationalProductWitness (norm_multiply)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_associative add_congr multiply_congr multiply_associative multiply_add)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalSupMetric (numeratorOf)
open RationalNonnegativePowers (fraction_congr fraction_multiply)
open RationalConvexClockRescale (fraction_rescale)
open GaussianMellinPowerNorm (halfReal)
open GaussianRationalSumMajorant (majorized)
open GaussianWeightedNormRoots (lower)
open GaussianRationalReciprocalCellDominance (timeScale reflectedWidth reflected_cell_majorized)
open GaussianWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def timeScaleSquare (P V b : PTm n) : PTm n :=
  fraction ((P*(b*b))*(P*(b*b))) ((V*V)*(V*V))

def weightScaleSquare (P V b : PTm n) : PTm n :=
  fraction ((P*b)*(P*b)) (V*V)

/-- The comparison error and the Mellin sample error scale differently. -/
def reflectedError (P V b E p A D : PTm n) : PTm n :=
  add (multiply (weightScaleSquare P V b) E)
    (multiply (timeScaleSquare P V b) (fraction (two*(A*A)) ((D*D)*unit p)))

private theorem norm_radius (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qnormSq (radiusPoint a b) ≐ fraction (a*a) (b*b) := by
  have hbb : Γ ⊢[PRAAx] le one (b*b) := by ipra_pos with [hb]
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (qnormSq_canonical _)
    (RationalNormalForm.normalize_well_formed _ _ hbb)
    (qnormSq_represents _ _ _ hb (radius_represents a b hb)) (fraction_represents _ _ hbb) hbb hbb
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq (radius_numerator_norm (Γ := Γ) a)]

/-- Read a product of nonnegative fractions directly at the desired denominator. -/
theorem fraction_product_of_cross {a b c d x y : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hy : Γ ⊢[PRAAx] le one y)
    (h : Γ ⊢[PRAAx] (a*c)*y ≐ x*(b*d)) :
    Γ ⊢[PRAAx] multiply (fraction a b) (fraction c d) ≐ fraction x y := by
  have hbd := positive_product b d hb hd
  exact (fraction_multiply a b c d hb hd).eqTrans
    ((fraction_rescale (a*c) (b*d) y hbd hy).eqSymm.eqTrans
      ((fraction_congr h (mul_comm (b*d) y)).eqTrans (fraction_rescale x y (b*d) hy hbd)))

private theorem low_weight_read (v P V b : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (timeScaleSquare P V b) (weightedNorm v V b) ≐
      multiply (weightScaleSquare P V b) (weightedNorm v b V) := by
  have hVV := positive_product V V hV hV
  have a : Γ ⊢[PRAAx] multiply (timeScaleSquare P V b) (fraction V b) ≐
      fraction (((P*b)*(P*b))*b) ((V*V)*V) :=
    fraction_product_of_cross (positive_product _ _ hVV hVV) hb (positive_product _ _ hVV hV) (by ipra_ring)
  have c := fraction_multiply ((P*b)*(P*b)) (V*V) b V hVV hV
  exact (multiply_associative (timeScaleSquare P V b) (fraction V b) (qnormSq v)).eqSymm.eqTrans
    ((multiply_congr (a.eqTrans c.eqSymm) (.eqRefl _)).eqTrans
      (multiply_associative (weightScaleSquare P V b) (fraction b V) (qnormSq v)))

private theorem high_weight_read (v P V b : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (weightScaleSquare P V b) (weightedNorm v V (P*b)) ≐ weightedNorm v (P*b) V := by
  let U := P*b
  have hU : Γ ⊢[PRAAx] le one U := positive_product P b hP hb
  have read : Γ ⊢[PRAAx] multiply (weightScaleSquare P V b) (fraction V U) ≐ fraction U V :=
    fraction_product_of_cross (positive_product V V hV hV) hU hV (by dsimp only [U]; ipra_ring)
  exact (multiply_associative (weightScaleSquare P V b) (fraction V U) (qnormSq v)).eqSymm.eqTrans
    (multiply_congr read (.eqRefl _))

/-- Both the low-time power bound and the weighted comparison
retain their errors under the exact reciprocal time scaling. -/
theorem scaled_squared_bound (v reflected u p P V b A D E : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hV : Γ ⊢[PRAAx] le one V) (hP : Γ ⊢[PRAAx] le one P)
    (power : Γ ⊢[PRAAx] rationalLE (qnormSq (qmul u v))
      (add (weightedNorm v V b) (fraction (two*(A*A)) ((D*D)*unit p))))
    (comparison : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm reflected V (P*b)) E)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (timeScale P V b) (qmul u v)))
      (add (weightedNorm reflected (P*b) V) (reflectedError P V b E p A D)) := by
  let ℓ := timeScaleSquare P V b
  let r := weightScaleSquare P V b
  let e := fraction (two*(A*A)) ((D*D)*unit p)
  let hi := weightedNorm reflected (P*b) V
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have hVVVV : Γ ⊢[PRAAx] le one ((V*V)*(V*V)) := by ipra_pos with [hV]
  have read : Γ ⊢[PRAAx] qnormSq (qmul (timeScale P V b) (qmul u v)) ≐ multiply ℓ (qnormSq (qmul u v)) :=
    (norm_multiply (timeScale P V b) (qmul u v)).eqTrans (multiply_congr (norm_radius (P*(b*b)) (V*V) hVV) (.eqRefl _))
  have signℓ : Γ ⊢[PRAAx] le (numeratorOf ℓ).neg (numeratorOf ℓ).pos :=
    nonnegative_of_representation ℓ _ _ hVVVV (fraction_represents _ _ hVVVV)
  have signR : Γ ⊢[PRAAx] le (numeratorOf r).neg (numeratorOf r).pos :=
    nonnegative_of_representation r _ _ hVV (fraction_represents _ _ hVV)
  have scaled := multiply_monotone ℓ _ _ signℓ power
  have lowRead := (multiply_add ℓ (weightedNorm v V b) e).eqTrans
    (add_congr (low_weight_read v P V b hV hb) (.eqRefl _))
  have low : Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (timeScale P V b) (qmul u v)))
      (add (multiply r (weightedNorm v b V)) (multiply ℓ e)) :=
    rationalLE_congr read.eqSymm lowRead scaled
  have highRead := (multiply_add r (weightedNorm reflected V (P*b)) E).eqTrans
    (add_congr (high_weight_read reflected P V b hP hV hb) (.eqRefl _))
  have high : Γ ⊢[PRAAx] rationalLE (multiply r (weightedNorm v b V)) (add hi (multiply r E)) :=
    rationalLE_congr (.eqRefl _) highRead (multiply_monotone r _ _ signR comparison)
  have both := add_monotone _ _ _ _ high (reflexive (multiply ℓ e))
  exact transitive low (rationalLE_congr (.eqRefl _) (add_associative hi (multiply r E) (multiply ℓ e)) both)

/-- The original critical-line power uses the same reciprocal scaling
and the same weighted comparison as a strip power. -/
theorem original_scaled_squared_bound (v reflected p z B P V b A D E : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B b V) (half : Γ ⊢[PRAAx] halfReal z B)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (comparison : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm reflected V (P*b)) E)) :
    let x := powerData z B b V
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (timeScale P V b) (qmul u v)))
      (add (weightedNorm reflected (P*b) V) (reflectedError P V b E p A D)) := by
  intro x u
  exact scaled_squared_bound v reflected u p P V b A D E hs.andE₂.andE₁ hs.andE₂.andE₂ hP
    (GaussianMellinCellNorm.original_cell_squared_bound v p z B b V A D hs half hD cap) comparison

/-- Consume the two paid finite errors in the original critical-line
Mellin cell and output a reflected majorant with exact width. -/
theorem original_reflected_cell_majorized (v reflected p z B P V a b A D E H : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B b V) (half : Γ ⊢[PRAAx] halfReal z B)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) (hH : Γ ⊢[PRAAx] le one H)
    (comparison : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm reflected V (P*b)) E))
    (pay : Γ ⊢[PRAAx] rationalLE (reflectedError P V b E p A D) (fraction one (H*H))) :
    let x := powerData z B b V
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] majorized (qmul (radiusPoint (monus b a) V) (qmul u v))
      (multiply (reflectedWidth P V a b) (add (lower reflected (P*b) V H) (fraction two H))) := by
  intro x u
  have square := original_scaled_squared_bound v reflected p z B P V b A D E hs half hP hD cap comparison
  have loss := add_monotone _ _ _ _ (reflexive (weightedNorm reflected (P*b) V)) pay
  exact reflected_cell_majorized (qmul u v) reflected P V a b H hP hs.andE₂.andE₂ ha hab hH
    (transitive square loss)

#print axioms original_scaled_squared_bound
#print axioms original_reflected_cell_majorized

end LeanProofs.IPRA.Analysis.GaussianMellinReciprocalScaledNorm
