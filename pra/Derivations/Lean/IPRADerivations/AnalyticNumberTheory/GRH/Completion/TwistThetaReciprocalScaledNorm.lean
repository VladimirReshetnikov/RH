import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalCellDominance
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness

/-! In the raw theta time coordinate, the weighted Poisson comparison
uses weights u and 1/(P·u). The original critical-line power sample
uses the reciprocal weight. The native scalar calculation transports
the Poisson error and the power observation error to the same row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalScaledNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianExponentialRealPart (squarePrecision)
open GaussianRationalHorner (qmul scalar_congr)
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
open TwistThetaLeftMellinPowerNorm (halfReal)
open GaussianRationalSumMajorant (majorized)
open TwistThetaMarkedEnvelope (lower)
open TwistThetaReciprocalCellDominance (timeScale reflectedWidth reflected_cell_majorized)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def timeScaleSquare (P V b : PTm n) : PTm n :=
  fraction ((P*(b*b))*(P*(b*b))) ((V*V)*(V*V))

def thetaScaleSquare (P V b : PTm n) : PTm n :=
  fraction ((P*b)*(P*b)) (V*V)

/-- The finite error keeps separate the sampled Poisson comparison and
the actual critical-line power observation. -/
def reflectedError (P V b E p A D : PTm n) : PTm n :=
  add (multiply (thetaScaleSquare P V b) E)
    (multiply (timeScaleSquare P V b) (fraction (two*(A*A)) ((D*D)*unit p)))

private theorem norm_radius (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qnormSq (radiusPoint a b) ≐ fraction (a*a) (b*b) := by
  have hbb : Γ ⊢[PRAAx] le one (b*b) := by ipra_pos with [hb]
  have rep := qnormSq_represents _ _ _ hb (radius_represents a b hb)
  have num : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (ComplexLogarithmRemainder.normSq (radiusNumerator a))) (ZT.ofNat (a*a)) := by
    apply ZT.derive
    rw [ZT.toZ_ofNat, ZT.toZ_ofNat, natEq (radius_numerator_norm (Γ := Γ) a)]
  have read := scalar_congr (.eqRefl _) num (.eqRefl _) rep
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (qnormSq_canonical _)
    (RationalNormalForm.normalize_well_formed _ _ hbb) read (fraction_represents _ _ hbb) hbb hbb
    (.eqRefl _)

private theorem low_weight_read (v P V b : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (timeScaleSquare P V b) (weightedNorm v V b) ≐
      multiply (thetaScaleSquare P V b) (weightedNorm v b V) := by
  let w := b*b
  let U := P*b
  let M := (U*U)*b
  let D := (V*V)*V
  let K := V*b
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have hVVVV : Γ ⊢[PRAAx] le one ((V*V)*(V*V)) := by ipra_pos with [hV]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hV] using [D]
  have hK : Γ ⊢[PRAAx] le one K := by ipra_pos with [hV, hb] using [K]
  have a : Γ ⊢[PRAAx] multiply (timeScaleSquare P V b) (fraction V b) ≐ fraction M D :=
    (fraction_multiply (P*w*(P*w)) ((V*V)*(V*V)) V b hVVVV hb).eqTrans
      ((fraction_congr (by dsimp only [w, M, U, K]; ipra_ring) (by dsimp only [D, K]; ipra_ring)).eqTrans
        (fraction_rescale M D K hD hK))
  have c : Γ ⊢[PRAAx] multiply (thetaScaleSquare P V b) (fraction b V) ≐ fraction M D :=
    fraction_multiply (U*U) (V*V) b V hVV hV
  exact (multiply_associative (timeScaleSquare P V b) (fraction V b) (qnormSq v)).eqSymm.eqTrans
    ((multiply_congr (a.eqTrans c.eqSymm) (.eqRefl _)).eqTrans
      (multiply_associative (thetaScaleSquare P V b) (fraction b V) (qnormSq v)))

private theorem high_weight_read (v P V b : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] multiply (thetaScaleSquare P V b) (weightedNorm v V (P*b)) ≐ weightedNorm v (P*b) V := by
  let U := P*b
  let K := V*U
  have hVV : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have hU : Γ ⊢[PRAAx] le one U := by ipra_pos with [hP, hb] using [U]
  have hK : Γ ⊢[PRAAx] le one K := by ipra_pos with [hV, hU] using [K]
  have read : Γ ⊢[PRAAx] multiply (thetaScaleSquare P V b) (fraction V U) ≐ fraction U V :=
    (fraction_multiply (U*U) (V*V) V U hVV hU).eqTrans
      ((fraction_congr (by dsimp only [K]; ipra_ring) (by dsimp only [K]; ipra_ring)).eqTrans
        (fraction_rescale U V K hV hK))
  exact (multiply_associative (thetaScaleSquare P V b) (fraction V U) (qnormSq v)).eqSymm.eqTrans
    (multiply_congr read (.eqRefl _))

/-- Both the low-time power bound and the sampled Poisson comparison
retain their errors under the exact reciprocal time scaling. -/
theorem scaled_squared_bound (v reflected u p P V b A D E : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hV : Γ ⊢[PRAAx] le one V) (hP : Γ ⊢[PRAAx] le one P)
    (power : Γ ⊢[PRAAx] rationalLE (qnormSq (qmul u v))
      (add (weightedNorm v V b) (fraction (two*(A*A)) ((D*D)*unit p))))
    (poisson : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm reflected V (P*b)) E)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (timeScale P V b) (qmul u v)))
      (add (weightedNorm reflected (P*b) V) (reflectedError P V b E p A D)) := by
  let ℓ := timeScaleSquare P V b
  let r := thetaScaleSquare P V b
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
    rationalLE_congr (.eqRefl _) highRead (multiply_monotone r _ _ signR poisson)
  have both := add_monotone _ _ _ _ high (reflexive (multiply ℓ e))
  exact transitive low (rationalLE_congr (.eqRefl _) (add_associative hi (multiply r E) (multiply ℓ e)) both)

/-- The original critical-line power uses the same reciprocal scaling
and the same sampled Poisson comparison as a strip power. -/
theorem original_scaled_squared_bound (v reflected p z B P V b A D E : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B b V) (half : Γ ⊢[PRAAx] halfReal z B)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (poisson : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm reflected V (P*b)) E)) :
    let x := powerData z B b V
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (timeScale P V b) (qmul u v)))
      (add (weightedNorm reflected (P*b) V) (reflectedError P V b E p A D)) := by
  intro x u
  exact scaled_squared_bound v reflected u p P V b A D E hs.andE₂.andE₁ hs.andE₂.andE₂ hP
    (TwistThetaLeftMellinCellNorm.original_cell_squared_bound v p z B b V A D hs half hD cap) poisson

/-- Consume the two paid finite errors in the original critical-line
Mellin cell and output its reflected detector row with exact width. -/
theorem original_reflected_cell_majorized (v reflected p z B P V a b A D E H : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B b V) (half : Γ ⊢[PRAAx] halfReal z B)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] bounded v A D)
    (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b) (hH : Γ ⊢[PRAAx] le one H)
    (poisson : Γ ⊢[PRAAx] rationalLE (weightedNorm v b V) (add (weightedNorm reflected V (P*b)) E))
    (pay : Γ ⊢[PRAAx] rationalLE (reflectedError P V b E p A D) (fraction one (H*H))) :
    let x := powerData z B b V
    let u := ap2 powerF (squarePrecision powerF p x) x
    Γ ⊢[PRAAx] majorized (qmul (radiusPoint (monus b a) V) (qmul u v))
      (multiply (reflectedWidth P V a b) (add (lower reflected (P*b) V H) (fraction two H))) := by
  intro x u
  have square := original_scaled_squared_bound v reflected p z B P V b A D E hs half hP hD cap poisson
  have loss := add_monotone _ _ _ _ (reflexive (weightedNorm reflected (P*b) V)) pay
  exact reflected_cell_majorized (qmul u v) reflected P V a b H hP hs.andE₂.andE₂ ha hab hH
    (transitive square loss)

#print axioms original_scaled_squared_bound
#print axioms original_reflected_cell_majorized

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalScaledNorm
