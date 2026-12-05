import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm

/-! Exact endpoint factors for the two reweighted geometric suffixes.
Both rates use the common mass of the unmodified node ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalSuffixFactors

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_congr radius_multiply radius_numerator_norm radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianRationalHorner (ofGaussian_canonical positive_product qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (commute_nested power_add)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr power powerF qone reciprocal reciprocal_canonical)
open GaussianRationalRoundedPower (multiplication_difference multiply_distance_bound)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open GaussianRationalTravelScaling (diagonal_point inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_minus_ratio (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (hle : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] qsub qone (radiusPoint U V) ≐ radiusPoint (monus V U) V := by
  let X := radiusPoint U V
  let G := radiusPoint (monus V U) V
  have sum := (radius_add_same U (monus V U) V hV).eqTrans
    ((radius_congr (eq_add_of_le hle).eqSymm (.eqRefl V)).eqTrans (diagonal_point V hV))
  exact (qsub_congr sum.eqSymm (.eqRefl X)).eqTrans
    (qadd_sub_cancel X G (ofGaussian_canonical _ _ hV))

/-- A geometric suffix after its original clipped entry has exactly
the coefficient-weighted entry minus terminal value divided by the
gap of its rational rate. -/
theorem normalized_suffix (C U V j N : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (huv : Γ ⊢[PRAAx] lt U V) (hj : Γ ⊢[PRAAx] le j N) :
    let y := radiusPoint U V
    let c := radiusPoint C one
    let L := monus N j
    Γ ⊢[PRAAx] qmul c (qmul (power y j) (geometricSum y L)) ≐
      qmul (radiusPoint V (monus V U))
        (qsub (qmul c (power y j)) (qmul c (power y N))) := by
  intro y c L
  let q := qsub qone y
  let g := monus V U
  let z := radiusPoint V g
  let b := power y j
  let s := geometricSum y L
  let P := qmul c (qmul b s)
  let A := qmul c b
  have hg : Γ ⊢[PRAAx] le one g := Common.one_le_monus_of_lt U V huv
  have inverse : Γ ⊢[PRAAx] qmul z q ≐ qone :=
    (qmul_congr (.eqRefl z) (one_minus_ratio U V hV (le_of_lt huv))).eqTrans
      (inverse_radius g V hg hV)
  have scaled : Γ ⊢[PRAAx] qmul q P ≐ qmul A (qsub qone (power y L)) :=
    (commute_nested q c (qmul b s)).eqTrans
      ((qmul_congr (.eqRefl c) (commute_nested q b s)).eqTrans
        ((qmul_associative c b (qmul q s)).eqSymm.eqTrans
          (qmul_congr (.eqRefl A) (GaussianRationalFiniteGeometric.finite y L))))
  have endpoint : Γ ⊢[PRAAx] qmul A (power y L) ≐ qmul c (power y N) :=
    (qmul_associative c b (power y L)).eqTrans
      (qmul_congr (.eqRefl c) ((power_add y j L).eqSymm.eqTrans
        (congrAp2 powerF (eq_add_of_le hj).eqSymm (.eqRefl y))))
  have difference := (multiplication_difference A qone (power y L)).eqSymm.eqTrans
    (qsub_congr (qmul_one_right A (qmul_canonical c b)) endpoint)
  exact (qmul_roundtrip z q P inverse (qmul_canonical c (qmul b s))).eqSymm.eqTrans
    (qmul_congr (.eqRefl z) (scaled.eqTrans difference))

/-- The two independent gaps add in the denominator of the negative
suffix. This identity also pays its positive denominator. -/
theorem combined_gap (U V X Y : PTm n)
    (huv : Γ ⊢[PRAAx] le U V) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] monus (V*Y) (U*X) ≐ monus V U*Y+U*monus Y X := by
  apply Common.monus_of_eq
  exact (congrMul (eq_add_of_le huv) (.eqRefl Y)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] (U+monus V U)*Y ≐ U*Y+monus V U*Y).eqTrans
      ((congrAdd (congrMul (.eqRefl U) (eq_add_of_le hxy)) (.eqRefl _)).eqTrans (by ipra_ring)))

/-- The original common mass is at most the denominator of either
clipped suffix factor. -/
theorem gap_covers_common_mass (U V X Y : PTm n)
    (huv : Γ ⊢[PRAAx] le U V) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] le (monus V U*Y) (monus (V*Y) (U*X)) :=
  le_congr (.eqRefl _) (combined_gap U V X Y huv hxy).eqSymm (le_add_right _ _)

/-- Normalizing the combined-rate suffix by the same pure geometric
mass gives the literal quotient of the two gaps. -/
theorem suffix_on_common_mass (U V X Y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hY : Γ ⊢[PRAAx] le one Y)
    (huv : Γ ⊢[PRAAx] lt U V) (hxy : Γ ⊢[PRAAx] le X Y) :
    let G := monus (V*Y) (U*X)
    Γ ⊢[PRAAx] qmul (radiusPoint (monus V U) V) (radiusPoint (V*Y) G) ≐
      radiusPoint (monus V U*Y) G := by
  intro G
  let A := monus V U*Y
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ (Common.one_le_monus_of_lt U V huv) hY
  have hG : Γ ⊢[PRAAx] le one G := le_trans hA
    (gap_covers_common_mass U V X Y (le_of_lt huv) hxy)
  exact (radius_multiply (monus V U) V (V*Y) G hV hG).eqTrans
    ((radius_congr (by unfold A; ipra_ring) (mul_comm V G)).eqTrans (radius_rescale A G V hG hV))

/-- The normalized positive suffix factor is one because its
growth numerator and denominator are the same. -/
theorem positive_suffix_on_common_mass (U V Y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hY : Γ ⊢[PRAAx] le one Y)
    (huv : Γ ⊢[PRAAx] lt U V) :
    Γ ⊢[PRAAx] qmul (radiusPoint (monus V U) V) (radiusPoint (V*Y) (monus (V*Y) (U*Y))) ≐ qone := by
  let A := monus V U*Y
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ (Common.one_le_monus_of_lt U V huv) hY
  have gap : Γ ⊢[PRAAx] monus (V*Y) (U*Y) ≐ A :=
    (combined_gap U V Y Y (le_of_lt huv) (le_refl Y)).eqTrans
      ((congrAdd (.eqRefl _) ((congrMul (.eqRefl _) (monus_self Y)).eqTrans (mul_zero U))).eqTrans (add_zero _))
  exact (suffix_on_common_mass U V Y Y hV hY huv (le_refl Y)).eqTrans
    ((radius_congr (.eqRefl A) gap).eqTrans (diagonal_point A hA))

/-- The normalized negative suffix factor is bounded by one at every
rational node where the node ratio is strictly below one. -/
theorem negative_suffix_factor_bounded (U V X Y : PTm n)
    (hY : Γ ⊢[PRAAx] le one Y) (huv : Γ ⊢[PRAAx] lt U V) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] bounded (radiusPoint (monus V U*Y) (monus (V*Y) (U*X))) one one := by
  let A := monus V U*Y
  let G := monus (V*Y) (U*X)
  have low : Γ ⊢[PRAAx] le A G := gap_covers_common_mass U V X Y (le_of_lt huv) hxy
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ (Common.one_le_monus_of_lt U V huv) hY
  have hG := le_trans hA low
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hG (le_refl one)
    (le_congr (Common.mul_one_right A).eqSymm (one_mul G).eqSymm low) (radius_bounded A G hG)

private theorem combined_complement (U V X Y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hY : Γ ⊢[PRAAx] le one Y)
    (huv : Γ ⊢[PRAAx] le U V) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] qsub qone (qmul (radiusPoint X Y) (radiusPoint U V)) ≐
      radiusPoint (monus (V*Y) (U*X)) (V*Y) := by
  have prod := (radius_multiply X Y U V hY hV).eqTrans (radius_congr (mul_comm X U) (mul_comm Y V))
  exact (qsub_congr (.eqRefl _) prod).eqTrans
    (one_minus_ratio (U*X) (V*Y) (positive_product _ _ hV hY)
      (le_trans (mul_le_mul_right X huv) (mul_le_mul_left V hxy)))

private theorem combined_complement_lower (U V X Y B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hY : Γ ⊢[PRAAx] le one Y) (hB : Γ ⊢[PRAAx] le one B)
    (huv : Γ ⊢[PRAAx] le U V) (hxy : Γ ⊢[PRAAx] le X Y)
    (hgap : Γ ⊢[PRAAx] le (V*Y) (B*monus (V*Y) (U*X))) :
    Γ ⊢[PRAAx] lower (qsub qone (qmul (radiusPoint X Y) (radiusPoint U V))) one B := by
  let D := V*Y
  let G := monus D (U*X)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hV hY
  have rad := lower_from_representation (radiusPoint G D) (radiusNumerator G) D one B hD hB
    (radius_represents G D hD)
    (le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] (B*G)*(B*G) ≐ B*B*(G*G)).eqTrans
        (congrMul (.eqRefl _) (radius_numerator_norm G).eqSymm))
      (sq_le_sq (show Γ ⊢[PRAAx] le D (B*G) from hgap)))
  exact lower_congr (combined_complement U V X Y hV hY huv hxy).eqSymm
    (.eqRefl one) (.eqRefl B) rad

/-- The normalized negative factor is the literal rational quotient
of the two departures from one. -/
theorem negative_suffix_factor_quotient (U V X Y B : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hY : Γ ⊢[PRAAx] le one Y) (hB : Γ ⊢[PRAAx] le one B)
    (huv : Γ ⊢[PRAAx] lt U V) (hxy : Γ ⊢[PRAAx] le X Y)
    (hgap : Γ ⊢[PRAAx] le (V*Y) (B*monus (V*Y) (U*X))) :
    Γ ⊢[PRAAx] quotient (qsub qone (radiusPoint U V)) (qsub qone (qmul (radiusPoint X Y) (radiusPoint U V))) ≐
      radiusPoint (monus V U*Y) (monus (V*Y) (U*X)) := by
  let b := qsub qone (qmul (radiusPoint X Y) (radiusPoint U V))
  let D := V*Y
  let G := monus D (U*X)
  let w := radiusPoint D G
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hV hY
  have hG : Γ ⊢[PRAAx] le one G := le_trans
    (positive_product _ _ (Common.one_le_monus_of_lt U V huv) hY)
    (gap_covers_common_mass U V X Y (le_of_lt huv) hxy)
  have wb : Γ ⊢[PRAAx] qmul w b ≐ qone :=
    (qmul_congr (.eqRefl w) (combined_complement U V X Y hV hY (le_of_lt huv) hxy)).eqTrans
      (inverse_radius G D hG hD)
  have cancel := reciprocal_identity_of_lower b one B (le_refl one) hB
    (combined_complement_lower U V X Y B hV hY hB (le_of_lt huv) hxy hgap)
  have inv : Γ ⊢[PRAAx] reciprocal b ≐ w :=
    (qmul_roundtrip w b (reciprocal b) wb (reciprocal_canonical b)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) cancel).eqTrans (qmul_one_right w (ofGaussian_canonical _ _ hG)))
  exact (qmul_congr (one_minus_ratio U V hV (le_of_lt huv)) inv).eqTrans
    (suffix_on_common_mass U V X Y hV hY huv hxy)

private theorem unit_radius (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le A D) :
    Γ ⊢[PRAAx] bounded (radiusPoint A D) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hD (le_refl one)
    (le_congr (Common.mul_one_right A).eqSymm (one_mul D).eqSymm h) (radius_bounded A D hD)

private theorem one_sub_distance (u v E H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (near : Γ ⊢[PRAAx] distanceBounded u v E H) :
    Γ ⊢[PRAAx] distanceBounded (qsub qone u) (qsub qone v) E H :=
  distance_congr (.eqRefl _) (.eqRefl _) (zero_add E) (.eqRefl _)
    (distance_difference_same qone u qone v zero E H hH (distance_refl_zero qone H hH) near)

/-- Moving the rational node changes the factor by a bound paid by
its coarse gap floors, with the same independent distance clock H. -/
theorem negative_suffix_factor_distance (U V W Z X Y B D E H : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hZ : Γ ⊢[PRAAx] le one Z) (hY : Γ ⊢[PRAAx] le one Y)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (huv : Γ ⊢[PRAAx] lt U V) (hwz : Γ ⊢[PRAAx] lt W Z) (hxy : Γ ⊢[PRAAx] le X Y)
    (hgap : Γ ⊢[PRAAx] le (V*Y) (B*monus (V*Y) (U*X)))
    (hgap' : Γ ⊢[PRAAx] le (Z*Y) (D*monus (Z*Y) (W*X)))
    (near : Γ ⊢[PRAAx] distanceBounded (radiusPoint U V) (radiusPoint W Z) E H) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (monus V U*Y) (monus (V*Y) (U*X)))
      (radiusPoint (monus Z W*Y) (monus (Z*Y) (W*X))) (E*B+B*D*E) H := by
  let u := radiusPoint U V
  let v := radiusPoint W Z
  let r := radiusPoint X Y
  let a := qsub qone u
  let c := qsub qone v
  let b := qsub qone (qmul r u)
  let d := qsub qone (qmul r v)
  have hlow : Γ ⊢[PRAAx] lower b one B := combined_complement_lower U V X Y B hV hY hB (le_of_lt huv) hxy hgap
  have hlow' : Γ ⊢[PRAAx] lower d one D := combined_complement_lower W Z X Y D hZ hY hD (le_of_lt hwz) hxy hgap'
  have hc : Γ ⊢[PRAAx] bounded c one one :=
    bound_congr (one_minus_ratio W Z hZ (le_of_lt hwz)).eqSymm (.eqRefl _) (.eqRefl _)
      (unit_radius (monus Z W) Z hZ (Common.monus_le_self Z W))
  have nearNumerator := one_sub_distance u v E H hH near
  have nearDenominator := one_sub_distance (qmul r u) (qmul r v) E H hH
    (multiply_distance_bound r u v E H hH (unit_radius X Y hY hxy) near)
  exact distance_congr (negative_suffix_factor_quotient U V X Y B hV hY hB huv hxy hgap)
    (negative_suffix_factor_quotient W Z X Y D hZ hY hD hwz hxy hgap')
    (congrAdd (.eqRefl _) (one_mul (B*D*E))) (.eqRefl H)
    (quotient_distance a c b d E E B D one H hB hD hH hlow hlow' hc nearNumerator nearDenominator)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalSuffixFactors
