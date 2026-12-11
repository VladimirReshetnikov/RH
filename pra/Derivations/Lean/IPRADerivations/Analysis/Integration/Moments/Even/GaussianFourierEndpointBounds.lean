import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseNorm
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierProductCell
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTangent

/-! Quantitative endpoint control for the bilateral Gaussian Fourier
grid. The common real weight pays the phase difference at the origin,
and the Gaussian decay pays both large endpoints uniformly in phase. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierEndpointBounds

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerDecayFactorBounds (original_half_decay_factor_bound fraction_is_radius_point)
open GaussianEulerDecayIncrement (decay_observation_uniform_bound)
open GaussianEulerIntegrandName (decayPoint decayF decayData)
open GaussianExponentialSmallPerturbation (finite_perturbation)
open GaussianFourierMomentCommonGrid (weight)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierPhaseNorm (phase_bound_three)
open GaussianFourierPhasePoint (point point_bound)
open GaussianFourierProductCell (observation)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameRingLaws (three)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRadiusExponentialName (sample_at sample_canonical index inputPrecision)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul positive_product ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalPowerAlgebra (power_one qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_product bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem phase_near_one (s : Bool) (p R A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hA : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] distanceBounded (phase s p R A B) qone (num 3*A) B := by
  let q := point s A B
  let K := index R p
  let j := inputPrecision R p
  have read : Γ ⊢[PRAAx] phase s p R A B ≐ scalarSum q K :=
    (sample_at constantF R p q).eqTrans (sum_index_congr scalarBody (.eqRefl (succ K)) (constant_at j q))
  have norm := point_bound s A B A B hB hB (le_congr (mul_comm A B) (.eqRefl _) (le_refl (A*B)))
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (finite_perturbation q A B K hB hA norm)

/-- The discrepancy of the reflected observations at a positive inner
endpoint is at most eighteen times its distance from the common zero
phase, measured in the original frequency scale. -/
theorem inner_seam (p R k b A B c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (near : Γ ⊢[PRAAx] le (k*A) (b*B)) :
    Γ ⊢[PRAAx] distanceBounded (observation false p R k b A B c d) (observation true p R k b A B c d)
      (num 18*(k*A)) (b*B) := by
  let W := weight p A B c d
  let H := b*B
  let T := c*(A*A)
  let D := d*(B*B)
  have hH := positive_product (Γ := Γ) b B hb hB
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos with [hA, hc] using [T]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hB, hd] using [D]
  have wBound := decay_observation_uniform_bound T D p hT hD
  have pos := phase_near_one false p R (k*A) H hH near
  have neg := phase_near_one true p R (k*A) H hH near
  have joined := distance_triangle_same _ _ _ _ _ H hH pos (distance_symmetric _ _ _ _ hH neg)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold three; ipra_ring) (.eqRefl _)
    (distance_mul_left_one hH wBound joined)

private theorem inverse_decay_bound (a b p : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] bounded (ap2 decayF p (decayData a b)) (b*(unit p+two*a)) (a*unit p) := by
  let U := unit p
  let x := ap2 decayF p (decayData a b)
  let s := two*a
  let t := radiusPoint s b
  let v := fraction b s
  have hs := positive_product (Γ := Γ) two a Common.one_le_two ha
  have hU := unit_positive (Γ := Γ) p
  have hp : Γ ⊢[PRAAx] power t one ≐ t := power_one t (ofGaussian_canonical _ _ hb)
  have fact₁ : Γ ⊢[PRAAx] fact one ≐ one :=
    (ExponentialSeries.fact_succ' (Γ := Γ) zero).eqTrans
      ((congrMul ExponentialSeries.fact_zero' (.eqRefl one)).eqTrans (one_mul one))
  have read : Γ ⊢[PRAAx] unit one*fact one*U+two*pw s one ≐ two*(U+s) :=
    (congrAdd (congrMul (congrMul (pw_one two) fact₁) (.eqRefl U)) (congrMul (.eqRefl two) (pw_one s))).eqTrans
      (by ipra_ring)
  have product := bound_congr (qmul_congr hp (.eqRefl x)) read (.eqRefl U)
    (original_half_decay_factor_bound a b one p ha hb)
  have hv : Γ ⊢[PRAAx] bounded v b s := bound_congr (fraction_is_radius_point b s hs).eqSymm
    (.eqRefl _) (.eqRefl _) (radius_bounded b s hs)
  have undo : Γ ⊢[PRAAx] qmul v t ≐ qone :=
    (qmul_congr (.eqRefl v) (fraction_is_radius_point s b hb).eqSymm).eqTrans
      ((fraction_product b s s b hs hb).eqTrans
        ((GaussianCompactRiemannName.fraction_congr _ _ _ _ (mul_comm b s) (.eqRefl _)).eqTrans
          (fraction_one (s*b) (positive_product _ _ hs hb))))
  have canon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical x :=
    sample_canonical constantF _ p (decayPoint a b)
  have reduced : Γ ⊢[PRAAx] qmul v (qmul t x) ≐ x :=
    (qmul_associative v t x).eqSymm.eqTrans
      ((qmul_congr undo (.eqRefl x)).eqTrans ((qmul_commutative qone x).eqTrans (qmul_one_right x canon)))
  have bounded := bound_congr reduced (.eqRefl _) (.eqRefl _) (bounded_product v (qmul t x) b s (two*(U+s)) U hs hU hv product)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hs hU) (positive_product _ _ ha hU)
    (le_of_eq_add (d := zero) (by dsimp only [s, U]; ipra_ring)) bounded

/-- The actual phase-weighted outer endpoint is bounded by the inverse
square of its Gaussian argument plus explicit observation slack. The
bound is uniform in the phase radius. -/
theorem outer_endpoint (negative : Bool) (p R k b A B c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (hA : Γ ⊢[PRAAx] le one A)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (k*A) (R*(b*B))) :
    let T := c*(A*A)
    let D := d*(B*B)
    Γ ⊢[PRAAx] bounded (observation negative p R k b A B c d)
      (num 3*D*(unit p+two*T)) (T*unit p) := by
  intro T D
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos with [hc, hA] using [T]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hd, hB] using [D]
  have raw := inverse_decay_bound T D p hT hD
  have phase := phase_bound_three negative p R (k*A) (b*B) hR (positive_product _ _ hb hB) cap
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (bounded_product_one_right (positive_product _ _ hT (unit_positive p)) raw phase)

#print axioms inner_seam
#print axioms outer_endpoint

end LeanProofs.IPRA.Analysis.GaussianFourierEndpointBounds
