import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandRate

/-! Retain the 7/8 squared-norm reserve at the original phase clock for any rational lower bound fitting it. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandPhase

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (productBudget)
open CharacterRootUnitReserve (root_norm_square_distance)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_one radius_represents radius_numerator_norm)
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem phase_bound (p P a A B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le a P)
    (hB : Γ ⊢[PRAAx] le one B) (cap : Γ ⊢[PRAAx] le (num 8*(A*A)) ((num 7)*(B*B)))
    (late : Γ ⊢[PRAAx] le (phaseClock n) p) :
    Γ ⊢[PRAAx] lower (rootSample p P a) A B := by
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
  have widen : Γ ⊢[PRAAx] rationalLE (squaredTolerance A B)
      (fstT (radiusPoint (num 7) (num 8))) :=
    comparison_of_cleared _ _ _ _ _ _ (Common.one_le_mul _ _ hB hB) eight
      (squared_tolerance_represents _ _ hB) (radius_real_representation _ _ eight) cap
  exact transitive widen (rationalLE_congr (.eqRefl _) eq floor)

#print axioms phase_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandPhase
