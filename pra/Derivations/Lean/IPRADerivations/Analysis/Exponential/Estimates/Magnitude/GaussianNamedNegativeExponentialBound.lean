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
      (inverseData (two*Y) one (two*Y)) := by
  let A := two*Y
  let x := RationalGaussianEmbedding.embed (negative (natCode A))
  let y := decayPoint A one
  have e : Γ ⊢[PRAAx] x ≐ y :=
    (RationalGaussianEmbedding.embed_negative (natCode A)).eqTrans
      (MetricTactics.qnegative_congr (GaussianStirlingOddCoefficients.fraction_embed A one (le_refl one)))
  have names := GaussianExponentialRadiusIndependence.independent_radii_proper constantF constantF
    (GaussianNameBounds.U constantF x) (GaussianNameBounds.U constantF y) x y
    (exponential_input constantF x (constant_regular x)) (exponential_input constantF y (constant_regular y))
    (GaussianSignedNameExponentialOrder.constant_equal_cross x y e)
  exact cross_trans _ _ _ _ _ _ names
    (cross_symm _ _ _ _ (original_decay_matches_reciprocal A one A (le_refl one)))

private theorem doubled_order (q Y : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (negative (natCode Y))) :
    Γ ⊢[PRAAx] rationalLE (doubleScalar q) (negative (natCode (two*Y))) := by
  have rep := RationalRepresentations.represents_negative (Γ := Γ) _ _ _ (natCode_represents Y)
  have rep₂ := RationalRepresentations.represents_negative (Γ := Γ) _ _ _ (natCode_represents (two*Y))
  have sum := RationalRepresentations.represents_add _ _ _ _ _ _ rep rep
  have ord : Γ ⊢[PRAAx] rationalLE (add (negative (natCode Y)) (negative (natCode Y))) (negative (natCode (two*Y))) := by
    apply RationalArithmetic.order_of_representations _ _ _ _ _ _ sum rep₂
      (positive_product _ _ (le_refl one) (le_refl one)) (le_refl one)
    apply zle_of_toZ zero
    simp [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_neg, ZT.toZ_ofNat]
    ring
  exact RationalArgmin.transitive (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ h h) ord

private theorem inverse_reference_order (Y p : PTm n) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (ap2 (GaussianNameReciprocal.nameF expF) p (inverseData (two*Y) one (two*Y))))
      (squaredTolerance one (unit Y)) := by
  let Q := ap2 (GaussianNameReciprocal.nameF expF) p (inverseData (two*Y) one (two*Y))
  let U := unit (two*Y)
  let f := GaussianEuclideanDistanceName.fraction one U
  have hU := unit_positive (Γ := Γ) (two*Y)
  have norm : Γ ⊢[PRAAx] bounded Q one U := natural_inverse_sample_bound (two*Y) p
  have d := MetricTactics.distance_zero_of_bounded hU norm
  have raw := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hU d)
  have order := RationalConvexEndpointBudget.order_of_upper _ _ _ _ hU raw
  have c : Γ ⊢[PRAAx] f ≐ squaredTolerance one (unit Y) := by
    have e : Γ ⊢[PRAAx] unit (two*Y) ≐ unit Y*unit Y :=
      (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_add two Y Y)
    ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with
      [(one_mul one).eqSymm, e] using [f, GaussianEuclideanDistanceName.fraction, squaredTolerance]
  have rhs := (RationalAlgebra.add_congr RationalGaussianRealPart.real_zero (.eqRefl f)).eqTrans
    ((GaussianRationalLinearProduct.scalar_zero_add f (RationalNormalForm.normalize_well_formed _ _ hU)).eqTrans c)
  exact RationalArgmin.rationalLE_congr (.eqRefl _) rhs order

theorem squared_norm_upper (q Y p : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (negative (natCode Y))) :
    Γ ⊢[PRAAx] upper
      (qnormSq (ap2 expF (squarePrecision expF p (expData q)) (expData q)))
      (squaredTolerance one (unit Y)) two (unit p) := by
  let F := GaussianNameReciprocal.nameF expF
  let X := GaussianRealExponentialPositiveRepresentative.originalData (doubleScalar q)
  let Z := GaussianRealExponentialPositiveRepresentative.originalData (negative (natCode (two*Y)))
  let D := inverseData (two*Y) one (two*Y)
  have order : Γ ⊢[PRAAx] realOrder modulusF F (modulusData q) D :=
    GaussianNamedRealOrderTransport.transport modulusF expF expF F (modulusData q) X Z D
      (squared_exponential_real q) (reference_matches Y)
      (GaussianSignedRealExponentialOrder.original_signed_exponential_order _ _ (doubled_order q Y h))
  have base := upper_two_errors_same (unit_positive p) (real_order_at _ _ _ _ p p order)
  exact upper_congr (actual_squared_norm_sample q p) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (upper_order_right _ _ _ _ _ base (inverse_reference_order Y p))

/-- When the real argument is at most `−Y`, the finite norm bound is
`2⁻ʸ + 6·2⁻ᵖ`, at the actual exponential observation. -/
theorem constant_bound (q R Y p : PTm n) (hq : Γ ⊢[PRAAx] bounded q R one)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (negative (natCode Y))) :
    Γ ⊢[PRAAx] bounded (GaussianRadiusExponentialName.sample constantF R p q)
      (unit p+num 6*unit Y) (unit Y*unit p) := by
  let a := GaussianNameBounds.U constantF q
  let s := p+p
  let k := squarePrecision expF s (expData q)
  let U := unit Y
  let B := unit p
  let v := ap2 expF k (expData q)
  let w := ap2 expF p (expData q)
  let z := GaussianRadiusExponentialName.sample constantF R p q
  have hU := unit_positive (Γ := Γ) Y
  have hB := unit_positive (Γ := Γ) p
  have hUB := positive_product _ _ hU hB
  have sq := squared_norm_upper q Y s h
  have widen : Γ ⊢[PRAAx] upper (qnormSq v) (squaredTolerance one U) (two*two) (B*B) := by
    have same := upper_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_add two p p) sq
    exact RationalValueBounds.upper_mono _ _ _ _ _ _ (positive_product _ _ hB hB) same (by ipra_le!)
  have late := GaussianSquaredNormUpper.bound_of_squared_upper v one U two B hU hB widen
  have reg := GaussianRadiusExponentialName.name_regular (Γ := Γ) constantF a q (exponential_input constantF q (constant_regular q))
  have later : Γ ⊢[PRAAx] le p k := le_trans (le_add_right p p) (GaussianEulerVerticalNormTransfer.square_clock_later expF s (expData q))
  have near := distance_symmetric _ _ _ _ hB (GaussianNameEquivalence.point_at_later _ _ _ _ reg later)
  have finite := norm_from_distance_same hUB
    (distance_radius_mono w v two B (two*U) (U*B) hB hUB (by ipra_le!) near) late
  have align := GaussianExponentialRadiusIndependence.same_input_precision constantF R a q p
    (GaussianSignedNameExponentialOrder.constant_input q R hq) (exponential_input constantF q (constant_regular q))
  have result := norm_from_distance_same hUB
    (distance_radius_mono z w two B (two*U) (U*B) hB hUB (by ipra_le!) align) finite
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) result

#print axioms squared_norm_upper
#print axioms constant_bound

end LeanProofs.IPRA.Analysis.GaussianNamedNegativeExponentialBound
