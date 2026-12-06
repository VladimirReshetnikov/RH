import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowNearOneDerivativeBound
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalContractiveDifference
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! Use the exact normalized Taylor coefficients and a contractive
Horner difference to compare the original nearby scheduled values. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneVariation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalContractiveDifference (dividedValue divided_derivative_bound value_increment)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianRationalHorner (canonical evaluate qadd qmul qmul_canonical qzero)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPolynomialDilation (dilated dilation_evaluation)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one_right)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_right)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qadd_zero_right)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle normalized_coefficient_bounds)
open PrimeWindowNearOneDerivativeBound (circle_values derivativeCap inverseRadius scheduledBuffer)
open PrimeWindowNearOneTaylorBound (valueCap)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (termCountFor termCountFor_positive)
open RetainedTaylorEvaluationName (scheduled clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Uniform values on the radius (1/D) circle give an exact local
difference bound for the original polynomial. -/
theorem difference_from_circle (C d z w D A E M : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] canonical w)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hstep : Γ ⊢[PRAAx] distanceBounded w z A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(D*A)) E)
    (hcirc : Γ ⊢[PRAAx] evaluatedCircle (translated C d z) (radiusPoint one D) M one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C w) (evaluate C z) (num 8*(D*M)*A) E := by
  let T := translated C d z
  let r := radiusPoint one D
  let R := radiusPoint D one
  let F := dilated T d r
  let b := qmul R (qsub w z)
  let a : PTm n := qzero
  let V := dividedValue F a b
  let G := GaussianRationalHornerDerivative.evaluate F a
  have hT : Γ ⊢[PRAAx] length T ≐ succ d := translated_length C d z
  have hF : Γ ⊢[PRAAx] GaussianEuclideanResidualRadius.coefficientBounds F M :=
    normalized_coefficient_bounds T d r M hT hcirc
  have bCan : Γ ⊢[PRAAx] canonical b := qmul_canonical _ _
  have bx : Γ ⊢[PRAAx] bounded b (D*A) E :=
    bounded_product_one_left hE (radius_bounded D one (le_refl one)) hstep
  have half : Γ ⊢[PRAAx] bounded b one two :=
    bounded_radius_mono _ _ _ _ _ hE Common.one_le_two (le_congr (by ipra_ring) (one_mul E).eqSymm hhalf) bx
  have aBound : Γ ⊢[PRAAx] bounded a one two := GaussianMonicResidualRadius.zero_bounded one two Common.one_le_two
  have diffB := qsub_zero_right b bCan
  have ab : Γ ⊢[PRAAx] distanceBounded b a one two := bound_congr diffB.eqSymm (.eqRefl _) (.eqRefl _) half
  have base : Γ ⊢[PRAAx] bounded G (num 4*M) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (GaussianRationalContractiveHorner.derivative_bounded F a one M aBound hF)
  have err : Γ ⊢[PRAAx] distanceBounded V G (num 4*M) one :=
    GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ Common.one_le_two (le_refl one)
      (le_of_eq_add (d := zero) (by ipra_ring)) (divided_derivative_bound F a b one M one two hF aBound half Common.one_le_two ab)
  have slope : Γ ⊢[PRAAx] bounded V (num 8*M) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same (le_refl one) err base)
  have inc : Γ ⊢[PRAAx] qsub (evaluate F b) (evaluate F a) ≐ qmul b V :=
    (value_increment F a b).eqTrans (qmul_congr diffB (.eqRefl _))
  have localDiff : Γ ⊢[PRAAx] distanceBounded (evaluate F b) (evaluate F a) (num 8*(D*M)*A) E :=
    bound_congr inc.eqSymm (by ipra_ring) (.eqRefl _) (bounded_product_one_right hE bx slope)
  have inverse : Γ ⊢[PRAAx] qmul r R ≐ GaussianRationalReciprocal.qone := inverse_radius D one hD (le_refl one)
  have recover : Γ ⊢[PRAAx] qmul r b ≐ qsub w z :=
    GaussianRationalInvertibleNorm.qmul_roundtrip r R (qsub w z) inverse (qsub_canonical w z)
  have wRead : Γ ⊢[PRAAx] evaluate F b ≐ evaluate C w :=
    (dilation_evaluation T d r b hT).eqTrans
      ((translation_evaluation C d z (qmul r b) hC).eqTrans
        (evaluate_congr (.eqRefl C) ((qadd_congr (.eqRefl z) recover).eqTrans (add_sub_right z w hw))))
  have zRead : Γ ⊢[PRAAx] evaluate F a ≐ evaluate C z :=
    (dilation_evaluation T d r a hT).eqTrans
      ((translation_evaluation C d z (qmul r a) hC).eqTrans
        (evaluate_congr (.eqRefl C) ((qadd_congr (.eqRefl z) (qmul_zero_right r)).eqTrans (qadd_zero_right z hz))))
  exact distance_congr wRead zRead (.eqRefl _) (.eqRefl _) localDiff

/-- The original scheduled value changes by at most the near-one
quadratic logarithmic bound times the physical step and a factor eight. -/
theorem scheduled_distance (q o J k z w A E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q))
    (hk : Γ ⊢[PRAAx] le (clock zero) k)
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] canonical w)
    (hNear : Γ ⊢[PRAAx] distanceBounded z (centeredVertex J one zero one zero) one (inverseRadius q))
    (hE : Γ ⊢[PRAAx] le one E) (hstep : Γ ⊢[PRAAx] distanceBounded w z A E)
    (hhalf : Γ ⊢[PRAAx] le (two*(inverseRadius q*A)) E) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k w) (scheduled q o J k z) (num 8*derivativeCap q*A) E := by
  let C := scheduledBuffer q o J k
  let d := pred (termCountFor q J k)
  have hC : Γ ⊢[PRAAx] length C ≐ succ d :=
    (RetainedTaylorDegreeRefinement.table_length q o J k _).eqTrans (Common.pos_of_one_le (termCountFor_positive q J k))
  have hD : Γ ⊢[PRAAx] le one (inverseRadius q) :=
    GaussianRationalHorner.positive_product _ _ Common.one_le_two (Common.one_le_succ _)
  exact difference_from_circle C d z w (inverseRadius q) A E (valueCap q one) hC hz hw hD hE hstep hhalf
    (circle_values q o J k z d hq ho hk hC hNear)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneVariation
