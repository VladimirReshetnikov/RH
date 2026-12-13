import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginFloor
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder

/-! The leading derivative comparison uses positive lower bounds
for the actual phase, the unit imaginary direction and the shared
real π observation. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPhaseFloor

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (productBudget)
open CharacterRootUnitReserve (root_norm_square_distance)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_one radius_represents radius_numerator_norm)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianFourierPhasePoint (point native)
open GaussianSineProductImaginaryLogDerivativeTail (axis_norm)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalHorner (ofGaussian_represents)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalMetric (qnormSq squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRationalSyntheticDivision (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalGaussianEmbedding (embed)
open RationalRepresentations (represents_self)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalValueBounds (upper_congr upper_of_radius)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open TerminalVacuumJacobiSigmaDerivativeFactor (piValue)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A phase observation at the original norm clock is separated
from zero uniformly over its entire period. -/
theorem phase_floor (p P a : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le a P)
    (late : Γ ⊢[PRAAx] le (phaseClock n) p) :
    Γ ⊢[PRAAx] lower (rootSample p P a) (num 3) (num 4) := by
  let t : PTm n := binaryLength (num 8*productBudget)
  let z := rootSample p P a
  let y := fstT (embed (qnormSq z))
  let E := denominatorOf y
  let v := numeratorOf y
  have eight : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_le!
  have pay := (binary_length_correct (Γ := Γ) (num 8*productBudget)).andE₁
  have near := distance_radius_mono _ _ _ _ one (num 8) (unit_positive t) eight
    (le_congr (mul_comm _ _) (one_mul _).eqSymm pay) (root_norm_square_distance p P a t hP ha late)
  have coord := upper_of_radius _ _ _ _
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ eight
      (distance_symmetric _ _ _ _ eight near))
  have cut := RationalUpperRepresentation.upper_from_representations _ _ one E one (num 8) (ZT.ofNat one) v
    (radius_real_representation one one (le_refl one)) (represents_self y)
    (upper_congr (congrFst (radius_one (Γ := Γ))).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) coord)
  have signedFloor : Γ ⊢[PRAAx] zle (ZT.ofNat (num 7)*ZT.ofNat E) (v*ZT.ofNat (num 8)) := by
    ipra_zle2 2*zsl cut
  have floor : Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (num 7) (num 8))) y :=
    RationalArithmetic.order_of_representations _ _ _ _ _ _
      (radius_real_representation _ _ eight) (represents_self y) eight (RationalArgmin.denominator_positive y) signedFloor
  have eq : Γ ⊢[PRAAx] y ≐ qnormSq z :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ (GaussianRationalMetric.qnormSq_canonical _))
  have widen : Γ ⊢[PRAAx] rationalLE (squaredTolerance (num 3) (num 4))
      (fstT (radiusPoint (num 7) (num 8))) :=
    comparison_of_cleared _ _ _ _ _ _ (by ipra_le!) eight
      (squared_tolerance_represents _ _ (by ipra_le!)) (radius_real_representation _ _ eight) (by ipra_le!)
  exact transitive widen (rationalLE_congr (.eqRefl _) eq floor)

theorem imaginary_floor (A : PTm n) : Γ ⊢[PRAAx] lower (point false A one) A one :=
  lower_from_representation _ _ _ _ _ (le_refl one) (le_refl one)
    (ofGaussian_represents (native false A) one (le_refl one))
    (le_congr (by ipra_ring)
      ((congrMul (.eqRefl _) (axis_norm A)).eqTrans (by ipra_ring)).eqSymm (le_refl (A*A)))

theorem radius_floor (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] lower (radiusPoint A B) A B :=
  lower_from_representation _ _ _ _ _ hB hB (radius_represents A B hB)
    (le_congr (.eqRefl _) ((congrMul (.eqRefl _) (radius_numerator_norm A)).eqTrans (mul_comm _ _)).eqSymm (le_refl _))

/-- The literal π sample contributes at least two to the common
leading derivative factor. -/
theorem pi_floor (h : PTm n) : Γ ⊢[PRAAx] lower (piValue h) two one := by
  let A := piNumerator h
  let B := piDenominator h
  have guards := pi_guard (Γ := Γ) h
  have read := fraction_is_radius_point A B guards.andE₁
  exact lower_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalLowerOrder.lower_mono _ _ _ _ _ guards.andE₁ (le_refl one)
      (le_congr (.eqRefl _) (Common.mul_one_right A).eqSymm guards.andE₂)
      (radius_floor A B guards.andE₁))

#print axioms phase_floor
#print axioms imaginary_floor
#print axioms pi_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPhaseFloor
