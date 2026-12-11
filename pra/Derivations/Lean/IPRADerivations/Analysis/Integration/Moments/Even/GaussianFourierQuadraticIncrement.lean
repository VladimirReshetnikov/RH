import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentCommonGrid
import IPRADerivations.Analysis.Integration.Quadrature.SquareSubstitution.GaussianRationalQuadratureSquareCells
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayIncrement

/-! A quadratic remainder for the actual named Gaussian on a positive
rational cell. The linear term is the Gaussian value times the exact
linearized exponent, as needed when integrating its Fourier kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierQuadraticIncrement

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameRingLaws (three)
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayAddition (decay_point_add)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerDecayIncrement (decay_linear_increment decay_observation_uniform_bound)
open GaussianEulerIntegrandName (decayPoint decayF decayData)
open GaussianFourierMomentCommonGrid (weight)
open GaussianGammaFiniteApproximantName (exponentialInputData)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (distanceBounded qnegative_canonical)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qone qadd_congr qsub_congr qadd_sub_cancel)
open MetricTactics (qnegative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem decay_point_congr {a b c d : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ c) (hb : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] decayPoint a b ≐ decayPoint c d :=
  qnegative_congr (fraction_congr _ _ _ _ ha hb)

private theorem decay_point_cancel (K A D : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] decayPoint (K*A) (K*D) ≐ decayPoint A D :=
  qnegative_congr (fraction_cancel K A D hK hD)

private theorem decay_observation_congr (p a b c d : PTm n)
    (h : Γ ⊢[PRAAx] decayPoint a b ≐ decayPoint c d) :
    Γ ⊢[PRAAx] ap2 decayF p (decayData a b) ≐ ap2 decayF p (decayData c d) := by
  unfold decayData
  apply congrAp2 decayF (.eqRefl p)
  ipra_congr (exponentialInputData GaussianGammaCanonicalExponent.constantF (var 0) : PTm 1)
    with [h] using [exponentialInputData]

private theorem affine_distance (L E D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] distanceBounded (qadd qone (decayPoint (L+E) D)) (qadd qone (decayPoint L D)) E D := by
  let a := decayPoint L D
  let b := decayPoint E D
  have split : Γ ⊢[PRAAx] decayPoint (L+E) D ≐ qadd a b :=
    ((decay_point_add L D E D hD hD).eqTrans
      ((decay_point_congr (by ipra_ring) (.eqRefl _)).eqTrans (decay_point_cancel D (L+E) D hD hD))).eqSymm
  have diff : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (qadd qone (decayPoint (L+E) D))
      (qadd qone a) ≐ b :=
    (qsub_congr ((qadd_congr (.eqRefl qone) split).eqTrans (qadd_associative qone a b).eqSymm) (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (qnegative_canonical _))
  have radius := bound_congr (fraction_is_radius_point E D hD).eqSymm (.eqRefl _) (.eqRefl _)
    (radius_bounded E D hD)
  exact bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ hD radius)

/-- On a positive cell of width `E/B`, compare the next original
Gaussian sample with its linear step using the unchanged earlier sample.
The error is quadratic in the exact cell width, plus the dyadic sample
error. No derivative operation is assumed in the object theory. -/
theorem original_gaussian_linear_increment (p A E B c d M : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hE : Γ ⊢[PRAAx] le one E)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (two*A+E) M)
    (small : Γ ⊢[PRAAx] le (c*(E*(two*A+E))) (d*(B*B))) :
    let D := d*(B*B)
    let S := c*M
    Γ ⊢[PRAAx] distanceBounded (weight p (A+E) B c d)
      (qmul (weight p A B c d) (qadd qone (decayPoint (two*c*A*E) D)))
      ((three*(S*S)+three*c*D)*(E*E)*unit p+num 20*(D*D)) (D*D*unit p) := by
  intro D S
  let L := two*c*A*E
  let C := c*(E*E)
  let F := c*(E*(two*A+E))
  let T := c*(A*A)
  let P := unit p
  let Q := D*D*P
  let W := weight p A B c d
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hB, hd] using [D]
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos with [hA, hc] using [T]
  have hF : Γ ⊢[PRAAx] le one F := by ipra_pos with [hA, hE, hc] using [F]
  have hQ := positive_product (Γ := Γ) _ _ (positive_product _ _ hD hD) (unit_positive p)
  have aligned : Γ ⊢[PRAAx] ap2 decayF p (decayData (T*D+F*D) (D*D)) ≐ weight p (A+E) B c d := by
    apply decay_observation_congr
    exact (decay_point_congr (show Γ ⊢[PRAAx] T*D+F*D ≐ D*(c*((A+E)*(A+E))) by
      dsimp only [T, F]; ipra_ring) (.eqRefl _)).eqTrans (decay_point_cancel D _ D hD hD)
  have raw := decay_linear_increment T D F D p hT hD hF hD small
  have first := distance_congr aligned (.eqRefl _) (.eqRefl _) (.eqRefl _) raw
  have split : Γ ⊢[PRAAx] F ≐ L+C := by dsimp only [F, L, C]; ipra_ring
  have direct := distance_congr (qadd_congr (.eqRefl qone) (decay_point_congr split.eqSymm (.eqRefl D)))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (affine_distance L C D hD)
  have bridge := distance_mul_left_one hD (decay_observation_uniform_bound T D p hT hD) direct
  have scale := distance_radius_mono _ _ (three*C) D (three*C*D*P) Q hD hQ
    (le_of_eq_add (d := zero) (by dsimp only [Q]; ipra_ring)) bridge
  have both := distance_triangle_same _ _ _ _ _ Q hQ first scale
  have linCap : Γ ⊢[PRAAx] le F (S*E) :=
    le_congr (.eqRefl _) (by dsimp only [S]; ipra_ring) (mul_le_mul_left c (mul_le_mul_left E cap))
  have squareCap := mul_le_mul_right P (mul_le_mul_left three (Common.mul_le_mul linCap linCap))
  have clears : Γ ⊢[PRAAx] le (three*F*F*P+num 20*(D*D)+three*C*D*P)
      ((three*(S*S)+three*c*D)*(E*E)*P+num 20*(D*D)) :=
    le_congr (by dsimp only [C]; ipra_ring) (by dsimp only [C]; ipra_ring)
      (add_le_add_right (num 20*(D*D)+three*C*D*P) squareCap)
  exact distance_radius_mono_same hQ clears both

#print axioms original_gaussian_linear_increment

end LeanProofs.IPRA.Analysis.GaussianFourierQuadraticIncrement
