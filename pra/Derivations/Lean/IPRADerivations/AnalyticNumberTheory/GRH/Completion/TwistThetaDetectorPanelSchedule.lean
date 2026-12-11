import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelIntegralBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorSchedule
import IPRADerivations.Analysis.Logarithm.FiniteSeries.Composition.GaussianFiniteLogarithmWeightedNorm
import IPRADerivations.Analysis.Trigonometry.Arctangent.PartialSums.GaussianArctangentExponentialPrefix

/-! The existing literal score grid already funds the refined panel
modulus, by a bound on the actual named π observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorPanelSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianArctangentExponentialPrefix (original_mesh_source total total_le)
open GaussianDescentClockArithmetic (ceiling_least)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianFiniteLogarithmWeightedNorm (radius_norm1)
open GaussianGammaHalfPiName (meshAt clearing)
open GaussianGeneralFTAConstants (ceilL1 l1_natural_representation)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalL1 (qL1 qL1_represents)
open GaussianRationalMetric (comparison_of_cleared comparison_to_cleared)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (positivePart)
open RationalSupMetric (numeratorOf denominatorOf)
open TwistChoiceCount (width widthExponent gammaExponent)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaDetectorSchedule (timeRoot timeCutoff)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaPanelIntegralBound (panelMesh)
open TwistThetaPanelSchedule (mesh slope)
open TwistThetaTruncationGrid (rootScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pi_sample_upper (p : PTm n) :
    Γ ⊢[PRAAx] le (piNumerator p) (num 4*piDenominator p) := by
  let M := meshAt p
  let L := clearing p
  have estimate := total_le M M L (original_mesh_source (Γ := Γ) p) (le_refl M)
  apply mul_le_cancel_at (hd := Common.pos_of_one_le (original_mesh_source (Γ := Γ) p).andE₁)
  exact le_congr (by unfold piNumerator; dsimp only [M, L, total, BaselQuadrature.Q]; ipra_ring)
    (by unfold piDenominator GaussianArctangentDivisionAngles.quarterDenominator; dsimp only [M, L]; ipra_ring)
    (mul_le_mul_right (num 4) estimate)

/-- The radius used by the detector is the L¹ ceiling of the first
actual π observation, plus two. It is uniformly at most six. -/
theorem pi_radius_upper (x : PTm n) : Γ ⊢[PRAAx] le (piBound x) (num 6) := by
  let p : PTm n := zero
  let z := GaussianNameBounds.initial GaussianGammaHalfPiName.nameF x
  let A := piNumerator p
  let B := piDenominator p
  have hB := (pi_guard (Γ := Γ) p).andE₁
  have read : Γ ⊢[PRAAx] z ≐ radiusPoint A B := pi_sample_at p x
  have readL1 : Γ ⊢[PRAAx] qL1 (radiusPoint A B) ≐ qL1 z := by
    ipra_congr (qL1 (var 0) : PTm 1) with [read.eqSymm]
  have radiusRep := qL1_represents _ _ _ hB (radius_represents A B hB)
  have rep : Γ ⊢[PRAAx] RationalArithmetic.represents (qL1 z) (ZT.ofNat A) B := scalar_congr readL1 (hAB := .eqRefl _) (h := radiusRep) (by
    apply ZT.derive
    simp only [ZT.toZ_ofNat]
    exact natEq (radius_norm1 A))
  have bound : Γ ⊢[PRAAx] rationalLE (qL1 z) (fraction (num 4) one) :=
    comparison_of_cleared _ _ _ _ _ _ hB (le_refl one) rep (fraction_represents _ _ (le_refl one))
      (le_congr (one_mul A).eqSymm (.eqRefl _) (pi_sample_upper p))
  have clear := comparison_to_cleared _ _ _ _ _ _ (l1_natural_representation z)
    (fraction_represents _ _ (le_refl one)) bound
  have ceil : Γ ⊢[PRAAx] le (ceilL1 z) (num 4) :=
    ceiling_least _ _ _ (RationalArgmin.denominator_positive (qL1 z))
      (le_congr (one_mul (positivePart (numeratorOf (qL1 z)))) (mul_comm _ _) clear)
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ ceil (le_refl two))

/-- The concrete polynomial panel requirement is dominated by the
existing detector mesh once `8*piBound ≤ T`. -/
theorem existing_mesh_paid (N T z : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (enough : Γ ⊢[PRAAx] le (num 8*piBound z) T) :
    Γ ⊢[PRAAx] le (panelMesh N T z) (meshFactor T N) := by
  let P := pw (succ N) (num 4)
  have low := le_succ_self N (Γ := Γ)
  have n2 : Γ ⊢[PRAAx] le (N*N) P := le_trans
    (le_congr (Common.pw_two N) (.eqRefl _) (pw_le_pw two low))
    (pw_le_pw_exp (zero_lt_succ N) (by ipra_le!))
  have n4 : Γ ⊢[PRAAx] le (N*N*N*N) P :=
    le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw (num 4) low)
  have base : Γ ⊢[PRAAx] le (num 65536*T) (num 4194304*T*T) := by ipra_le! with [hT]
  have first := Common.mul_le_mul base n2
  have second := Common.mul_le_mul (mul_le_mul_left (num 12582912*T) enough) n4
  have total : Γ ⊢[PRAAx] le (panelMesh N T z) (num 16777216*T*T*P) :=
    le_congr (by unfold panelMesh mesh slope rootScale; ipra_ring) (by ipra_ring) (add_le_add₂ first second)
  exact le_congr (.eqRefl _) (congrMul (congrMul ((pw_numeral 2 24).eqSymm) (.eqRefl T)) (.eqRefl T)
    |> fun e => congrMul e (.eqRefl P)) total

private theorem scheduled_time_large (q k h : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le one k) : Γ ⊢[PRAAx] le (num 48) (timeCutoff q k h) := by
  have large : Γ ⊢[PRAAx] le (num 6) (widthExponent q k h) := by ipra_le! using [widthExponent]
  have w : Γ ⊢[PRAAx] le (num 64) (width q k h) :=
    le_congr (pw_numeral 2 6) (.eqRefl _) (pw_le_pw_exp Common.one_le_two large)
  have root : Γ ⊢[PRAAx] le (width q k h) (timeRoot q k h) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq)
  have hroot : Γ ⊢[PRAAx] le one (timeRoot q k h) := TwistThetaDetectorSchedule.time_root_positive q k h hq
  have raised : Γ ⊢[PRAAx] le (timeRoot q k h) (timeCutoff q k h) :=
    le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp hroot hk)
  exact le_trans (by ipra_le!) (le_trans w (le_trans root raised))

/-- The mesh already used by the funded literal score family is
sufficient for the panel integration proof at its scheduled time. -/
theorem scheduled_detector_mesh_paid (q k h N z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le one k) :
    let T := timeCutoff q k h
    Γ ⊢[PRAAx] le (panelMesh N T z) (meshFactor T N) := by
  intro T
  have large := scheduled_time_large q k h hq hk
  have enough : Γ ⊢[PRAAx] le (num 8*piBound z) T := le_trans
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 8) (pi_radius_upper z))) large
  exact existing_mesh_paid N T z (le_trans (by ipra_le!) large) enough

#print axioms pi_radius_upper
#print axioms scheduled_detector_mesh_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorPanelSchedule
