import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayLowerEnvelope
import IPRADerivations.Analysis.Euler.Integration.Decay.Quadrature.GaussianEulerDecayRealSamples
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.AlgebraTactics

/-! The common leading pair of the Jacobi normalizer has an explicit
positive norm at separately advanced Gaussian and phase clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginFloor

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootUnitReserve (root_norm_square_distance)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_one)
open GaussianEulerDecayLowerEnvelope (compact_decay_lower)
open GaussianEulerDecayMesh (observation)
open GaussianEulerDecayRealSamples (original_observation_axis)
open GaussianPositiveExponentialOrder (radius_real_representation)
open GaussianPositiveExponentialTermBound (as_lower_bound)
open GaussianPositiveRealArithmetic (positive sign)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (qnormSq squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRationalSyntheticDivision (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalGaussianEmbedding (embed)
open RationalRepresentations (represents_self)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalValueBounds (upper upper_congr upper_of_radius)
open TerminalVacuumJacobiOrigin (phase spatial term time timeDenominator)
open TerminalVacuumJacobiOriginSchedule (ceiling lowerDenominator denominator_positive head_time)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem paid_scalar_floor (y B H : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (clock : Γ ⊢[PRAAx] le (num 8*B) H) (h : Γ ⊢[PRAAx] upper (fstT (radiusPoint one B)) y one H) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint (num 7) (num 8*B))) y ⋏ sign y := by
  let E := denominatorOf y
  let v := numeratorOf y
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive y
  have eight : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_le!
  have hM := Common.one_le_mul _ _ eight hB
  have hH := le_trans hM clock
  have cut := RationalUpperRepresentation.upper_from_representations _ _ B E one H (ZT.ofNat one) v
    (radius_real_representation one B hB) (represents_self y) h
  have paid : Γ ⊢[PRAAx] zle (ZT.ofNat (num 7)*ZT.ofNat E) (v*ZT.ofNat (num 8*B)) := by
    apply AlgebraTactics.zt_mul_le_cancel_nat_left hH
    ipra_zle2 16*zsl cut+2*𝔞 E*sl clock
  have s : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v := by
    apply AlgebraTactics.zt_mul_le_cancel_nat_left hM
    ipra_zle2 2*zsl paid+14*𝔞 E
  have signRead : Γ ⊢[PRAAx] sign y := le_congr (zero_add _) (add_zero _) s
  exact .andI (RationalArithmetic.order_of_representations _ _ _ _ _ _
    (radius_real_representation _ _ hM) (represents_self y) hM hE paid) signRead

/-- A compact nonnegative exponential has a checked fractional norm
floor at an observation clock that pays its explicit exponent bound. -/
theorem decay_floor (q A D T : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le A (T*D)) (clock : Γ ⊢[PRAAx] le (num 8*pw (num 3) T) (unit q)) :
    Γ ⊢[PRAAx] lower (observation A D q) (num 7) (num 8*pw (num 3) T) := by
  let B := pw (num 3) T
  let z := observation A D q
  have hB : Γ ⊢[PRAAx] le one B := GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  have old := compact_decay_lower q A D T hd hA
  have point : Γ ⊢[PRAAx] fstT (radiusPoint one B) ≐ GaussianEuclideanDistanceName.fraction one B := by
    have exactSample := (GaussianEulerDecayOrder.fraction_embedding one B hB).eqTrans
      (GaussianEulerDecayFactorBounds.fraction_is_radius_point one B hB)
    exact (congrFst exactSample.eqSymm).eqTrans ((fst_pair _ _).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ hB)))
  have fields := paid_scalar_floor (fstT z) B (unit q) hB clock
    (upper_congr point.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) old)
  have positive : Γ ⊢[PRAAx] positive z :=
    .andI (original_observation_axis q _ _ hd) fields.andE₂
  exact as_lower_bound z (num 7) (num 8*B) positive
    (GaussianRadiusExponentialName.sample_canonical _ _ _ _) (Common.one_le_mul _ _ (by ipra_le!) hB) fields.andE₁

theorem head_gaussian_floor (q c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (clock : Γ ⊢[PRAAx] le (num 8*lowerDenominator c d) (unit q)) :
    Γ ⊢[PRAAx] lower (spatial q c d zero) (num 7) (num 8*lowerDenominator c d) :=
  decay_floor q (time c zero) (timeDenominator d) (ceiling c d) (denominator_positive d hd) (head_time c d hd) clock

def phaseClock (n : ℕ) : PTm n := phasePrecisionFloor (binaryLength (num 8*productBudget))

theorem phase_floor (p j : PTm n) (late : Γ ⊢[PRAAx] le (phaseClock n) p) :
    Γ ⊢[PRAAx] lower (phase p j) (num 3) (num 4) := by
  let o := phaseOrder (one : PTm n)
  let a := LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean.remainder
    (ZT.ofNat (TerminalVacuumJacobiOrigin.odd j*TerminalVacuumJacobiOrigin.odd j)) o
  let t : PTm n := binaryLength (num 8*productBudget)
  let z := phase p j
  let y := embed (qnormSq z)
  have ho := order_positive (Γ := Γ) one (le_refl one)
  have ha : Γ ⊢[PRAAx] le a o := le_of_lt (LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean.remainder_range _ _ ho)
  have eight : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_le!
  have pay := (binary_length_correct (Γ := Γ) (num 8*productBudget)).andE₁
  have near := distance_radius_mono _ _ _ _ one (num 8) (unit_positive t) eight
    (le_congr (mul_comm _ _) (one_mul _).eqSymm pay)
    (root_norm_square_distance p o a t ho ha late)
  have near' := distance_symmetric _ _ _ _ eight near
  have coord := upper_of_radius _ _ _ _
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ eight near')
  have h := paid_scalar_floor (fstT y) one (num 8) (le_refl one)
    (le_congr (Common.mul_one_right (num 8)).eqSymm (.eqRefl _) (le_refl (num 8)))
    (upper_congr (congrFst (radius_one (Γ := Γ))).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) coord)
  have e : Γ ⊢[PRAAx] fstT y ≐ qnormSq z :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ (GaussianRationalMetric.qnormSq_canonical _))
  have weaken : Γ ⊢[PRAAx] rationalLE (squaredTolerance (num 3) (num 4))
      (fstT (radiusPoint (num 7) (num 8*one))) :=
    comparison_of_cleared _ _ _ _ _ _ (by ipra_le!) (by ipra_le!)
      (squared_tolerance_represents _ _ (by ipra_le!)) (radius_real_representation _ _ (by ipra_le!))
      (by ipra_le!)
  exact transitive weaken (rationalLE_congr (.eqRefl _) e h.andE₁)

/-- The original equal leading pair has norm at least
`42/(32*3^T)`, where `T` is the computed Gaussian time ceiling. -/
theorem head_pair_floor (p q c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (phaseLate : Γ ⊢[PRAAx] le (phaseClock n) p)
    (clock : Γ ⊢[PRAAx] le (num 8*lowerDenominator c d) (unit q)) :
    Γ ⊢[PRAAx] lower (qadd (term p q c d zero) (term p q c d zero))
      (num 42) (num 32*lowerDenominator c d) := by
  let x := term p q c d zero
  let B := lowerDenominator c d
  have raw := product_lower _ _ _ _ _ _ (Common.one_le_mul _ _ (by ipra_le!)
    (GaussianFactorBudget.power_positive _ _ (by ipra_le!))) (by ipra_le!)
    (head_gaussian_floor q c d hd clock) (phase_floor p zero phaseLate)
  have twoLower : Γ ⊢[PRAAx] lower (radiusPoint two one) two one := by
    apply GaussianRationalLowerBounds.lower_from_representation _ _ one _ _ (le_refl one) (le_refl one)
      (GaussianDominantPairAlgebra.radius_represents two one (le_refl one))
    exact le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] two*two ≐ one*one*(two*two)).eqTrans
        (congrMul (.eqRefl _) (GaussianDominantPairAlgebra.radius_numerator_norm two).eqSymm))
      (le_refl (two*two))
  have doubled := product_lower (radiusPoint two one) x two one _ _ (le_refl one)
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!) (GaussianFactorBudget.power_positive _ _ (by ipra_le!)))
      (by ipra_le!)) twoLower raw
  exact lower_congr (by ipra_gauss_eq using [x,radiusPoint,GaussianDominantPairAlgebra.radiusNumerator])
    (by ipra_ring) (by unfold lowerDenominator; ipra_ring) doubled

#print axioms decay_floor
#print axioms head_gaussian_floor
#print axioms phase_floor
#print axioms head_pair_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiOriginFloor
