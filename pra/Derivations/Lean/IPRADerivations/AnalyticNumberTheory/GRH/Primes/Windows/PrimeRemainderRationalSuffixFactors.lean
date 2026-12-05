import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm

/-! Exact endpoint factors for the two reweighted geometric suffixes.
Both rates use the common mass of the unmodified node ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalSuffixFactors

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianRationalHorner (ofGaussian_canonical positive_product qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerAlgebra (commute_nested power_add)
open GaussianRationalReciprocal (power powerF qone)
open GaussianRationalRoundedPower (multiplication_difference)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalSuffixFactors
