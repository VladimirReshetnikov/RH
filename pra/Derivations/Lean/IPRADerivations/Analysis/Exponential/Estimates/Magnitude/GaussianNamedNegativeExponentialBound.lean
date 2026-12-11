import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedNonpositiveExponentialBound
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexEndpointBudget
import IPRADerivations.Analysis.Stirling.Expansions.OddSeries.GaussianStirlingOddCoefficients

/-! # Dyadic decay from a strictly negative real component -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedNegativeExponentialBound

open_ipra
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at scalar_coordinate_distance)
open GaussianExponentialRealPartMajorant
  (doubleScalar expF expData modulusF modulusData squared_exponential_real actual_squared_norm_sample)
open GaussianExponentialRealPart (squarePrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qnormSq squaredTolerance)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalLE)
open RationalArithmetic (add negative)
open RationalValueBounds (upper upper_congr upper_of_radius upper_order_right upper_two_errors_same)
open GaussianEulerDecayFactorBounds (natural_inverse_sample_bound original_decay_matches_reciprocal)
open GaussianEulerIntegrandName (decayPoint)
open GaussianPositiveRationalExponentialDecay (inverseData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric norm_from_distance_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reference_matches (Y : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent expF (GaussianNameReciprocal.nameF expF)
      (GaussianRealExponentialPositiveRepresentative.originalData (negative (natCode (two*Y))))
      (inverseData (two*Y) one (two*Y)) :=
  let A := two*Y
  let x := RationalGaussianEmbedding.embed (negative (natCode A))
  let y := decayPoint A one
  cross_trans _ _ _ _ _ _
    (GaussianExponentialRadiusIndependence.independent_radii_proper constantF constantF
      (GaussianNameBounds.U constantF x) (GaussianNameBounds.U constantF y) x y
      (exponential_input constantF x (constant_regular x)) (exponential_input constantF y (constant_regular y))
      (GaussianSignedNameExponentialOrder.constant_equal_cross x y
        ((RationalGaussianEmbedding.embed_negative (natCode A)).eqTrans
          (MetricTactics.qnegative_congr (GaussianStirlingOddCoefficients.fraction_embed A one (le_refl one))))))
    (cross_symm _ _ _ _ (original_decay_matches_reciprocal A one A (le_refl one)))

private theorem doubled_order (q Y : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (negative (natCode Y))) :
    Γ ⊢[PRAAx] rationalLE (doubleScalar q) (negative (natCode (two*Y))) := by
  have rep := RationalRepresentations.represents_negative (Γ := Γ) _ _ _ (natCode_represents Y)
  refine RationalArgmin.transitive (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ h h) ?_
  apply RationalArithmetic.order_of_representations _ _ _ _ _ _
    (RationalRepresentations.represents_add _ _ _ _ _ _ rep rep)
    (RationalRepresentations.represents_negative _ _ _ (natCode_represents (two*Y)))
    (positive_product _ _ (le_refl one) (le_refl one)) (le_refl one)
  apply zle_of_toZ zero; simp [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat]; ring

private theorem inverse_reference_order (Y p : PTm n) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (ap2 (GaussianNameReciprocal.nameF expF) p (inverseData (two*Y) one (two*Y))))
      (squaredTolerance one (unit Y)) := by
  let f := GaussianEuclideanDistanceName.fraction one (unit (two*Y))
  have hU := unit_positive (Γ := Γ) (two*Y)
  have c : Γ ⊢[PRAAx] f ≐ squaredTolerance one (unit Y) := by
    ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with
      [(one_mul one).eqSymm, (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_add two Y Y)]
      using [f, GaussianEuclideanDistanceName.fraction, squaredTolerance, unit]
  exact RationalArgmin.rationalLE_congr (.eqRefl _)
    ((RationalAlgebra.add_congr RationalGaussianRealPart.real_zero (.eqRefl f)).eqTrans
      ((GaussianRationalLinearProduct.scalar_zero_add f (RationalNormalForm.normalize_well_formed _ _ hU)).eqTrans c))
    (RationalConvexEndpointBudget.order_of_upper _ _ _ _ hU
      (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hU
        (MetricTactics.distance_zero_of_bounded hU (natural_inverse_sample_bound (two*Y) p)))))

theorem squared_norm_upper (q Y p : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (negative (natCode Y))) :
    Γ ⊢[PRAAx] upper
      (qnormSq (ap2 expF (squarePrecision expF p (expData q)) (expData q)))
      (squaredTolerance one (unit Y)) two (unit p) :=
  upper_congr (actual_squared_norm_sample q p) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (upper_order_right _ _ _ _ _
      (upper_two_errors_same (unit_positive p) (real_order_at _ _ _ _ p p
        (GaussianNamedRealOrderTransport.transport modulusF expF expF (GaussianNameReciprocal.nameF expF)
          (modulusData q) (GaussianRealExponentialPositiveRepresentative.originalData (doubleScalar q))
          (GaussianRealExponentialPositiveRepresentative.originalData (negative (natCode (two*Y))))
          (inverseData (two*Y) one (two*Y)) (squared_exponential_real q) (reference_matches Y)
          (GaussianSignedRealExponentialOrder.original_signed_exponential_order _ _ (doubled_order q Y h)))))
      (inverse_reference_order Y p))

/-- When the real argument is at most `−Y`, the finite norm bound is
`2⁻ʸ + 6·2⁻ᵖ`, at the actual exponential observation. -/
theorem constant_bound (q R Y p : PTm n) (hq : Γ ⊢[PRAAx] bounded q R one)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (negative (natCode Y))) :
    Γ ⊢[PRAAx] bounded (GaussianRadiusExponentialName.sample constantF R p q)
      (unit p+num 6*unit Y) (unit Y*unit p) := by
  let a := GaussianNameBounds.U constantF q
  let s := p+p
  let U := unit Y
  let B := unit p
  let v := ap2 expF (squarePrecision expF s (expData q)) (expData q)
  let w := ap2 expF p (expData q)
  have hU := unit_positive (Γ := Γ) Y
  have hB := unit_positive (Γ := Γ) p
  have hUB := positive_product _ _ hU hB
  have widen : Γ ⊢[PRAAx] upper (qnormSq v) (squaredTolerance one U) (two*two) (B*B) :=
    RationalValueBounds.upper_mono _ _ _ _ _ _ (positive_product _ _ hB hB)
      (upper_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_add two p p) (squared_norm_upper q Y s h)) (by ipra_le!)
  have near := distance_symmetric _ _ _ _ hB (GaussianNameEquivalence.point_at_later _ _ _ _
    (GaussianRadiusExponentialName.name_regular constantF a q (exponential_input constantF q (constant_regular q)))
    (le_trans (le_add_right p p) (GaussianEulerVerticalNormTransfer.square_clock_later expF s (expData q))))
  have finite := norm_from_distance_same hUB
    (distance_radius_mono w v two B (two*U) (U*B) hB hUB (by ipra_le!) near)
    (GaussianSquaredNormUpper.bound_of_squared_upper v one U two B hU hB widen)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same hUB
      (distance_radius_mono (GaussianRadiusExponentialName.sample constantF R p q) w two B (two*U) (U*B) hB hUB
        (by ipra_le!) (GaussianExponentialRadiusIndependence.same_input_precision constantF R a q p
          (GaussianSignedNameExponentialOrder.constant_input q R hq) (exponential_input constantF q (constant_regular q))))
      finite)

#print axioms squared_norm_upper
#print axioms constant_bound

end LeanProofs.IPRA.Analysis.GaussianNamedNegativeExponentialBound
