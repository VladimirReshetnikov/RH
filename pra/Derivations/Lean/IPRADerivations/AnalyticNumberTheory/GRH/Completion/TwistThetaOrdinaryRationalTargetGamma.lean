import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryTargetGamma
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripTargetAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedStoredResidual

/-! Read the stored Gamma comparison at the original rational target
rather than the rescaled encoding used by the maximum-principle grid. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRationalTargetGamma

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (evaluate ofGaussian qadd qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RectangularGridIndex (column row)
open TwistChoiceCount (gammaExponent)
open TwistThetaFineGammaFactor (factorClock)
open TwistThetaGammaStripChart (radius numerator denominator factorHeight factorGammaClock factorScaleClock factor_at_strip)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredResidual (storedGamma)
open TwistThetaOrdinaryTargetGamma (stored_gamma_at_target)
open TwistThetaRightProductAssembly (productError)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripGammaRadiusTransfer (factor_sample_argument_overlap)
open TwistThetaStripGammaWindow (stripFactorQuery stripFactorObservation)
open TwistThetaStripTargetAddress (targetIndex target_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gamma_argument_at_node (A D j : PTm n) (B : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ofGaussian (numerator A D j B) (denominator D) ≐
      qmul (radiusPoint one two) (qadd (node A B D) (radiusPoint (one+two*j) two)) := by
  have hΓ : Γ ⊢[PRAAx] le one (denominator D) := by ipra_pos with [hD] using [denominator]
  ipra_gauss_eq with [hD,hΓ] using [numerator, denominator, TwistThetaGammaStripChart.realNumerator,
    node, radiusPoint, radiusNumerator]

/-- The original target parameters give the actual native Gamma
observation. The comparison is preserved under the exact grid refinement. -/
theorem stored_gamma_at_rational_for_parity (t z Y h C A D M j : PTm n) (B : ZT n)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le one M)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (wide : Γ ⊢[PRAAx] le h Y) (hj : Γ ⊢[PRAAx] le j one) :
    let a := binaryLength (accuracyDenominator t)
    let g := stripFactorObservation a h A D j B
    Γ ⊢[PRAAx] distanceBounded (evaluate (TwistThetaRetainedStoredResidual.storedGamma j t z Y C) (node A B D)) g one (two*t) ⋏
      lower g one (pw two (gammaExponent (factorHeight h))) := by
  intro a g
  let b := M*D
  let i := targetIndex Y M A D B
  let d := TwistThetaStripGrid.denominator b
  let X := column (TwistThetaStripGrid.width b) i
  let I := TwistThetaStripGrid.imaginaryNumerator Y b (row (TwistThetaStripGrid.width b) i)
  let g₀ := stripFactorQuery a h X d j I
  let g₁ := stripFactorQuery a h A D j B
  let U := radius h
  let z₀ := numerator X d j I
  let z₁ := numerator A D j B
  have hor := le_trans hB (mul_le_mul_right D wide)
  have hb := Common.one_le_mul _ _ hM hD
  have hd := TwistThetaStripGrid.denominator_positive b hb
  ipra_rcases (target_address Y M A D B hM hD hA hor) as ⟨hi, exactPoint, _, absRead⟩
  have localOrd : Γ ⊢[PRAAx] le (zabs I) (h*d) :=
    le_congr absRead.eqSymm (by unfold d b TwistThetaStripGrid.denominator; ipra_ring)
      (mul_le_mul_left (two*M) hB)
  have grid := TwistThetaStripGrid.indexed_read Y b i hb
  have coord := grid.eqSymm.eqTrans exactPoint
  have region := (TwistThetaStripGrid.indexed_domain Y b i hb hi).andE₂.andE₁
  have sourceGrid := TwistThetaGammaFrozenKernel.strip_source h X d j I hd region localOrd hj
  have sourceOriginal := TwistThetaGammaFrozenKernel.strip_source h A D j B hD hA hB hj
  have same : Γ ⊢[PRAAx] ofGaussian z₀ (denominator d) ≐ ofGaussian z₁ (denominator D) := by
    have affine : Γ ⊢[PRAAx] qmul (radiusPoint one two) (qadd (node X I d) (radiusPoint (one+two*j) two)) ≐
        qmul (radiusPoint one two) (qadd (node A B D) (radiusPoint (one+two*j) two)) := by
      ipra_congr (qmul (var 0) (qadd (var 1) (var 2)) : PTm 3) with [.eqRefl _, coord, .eqRefl _]
    exact (gamma_argument_at_node X d j I hd).eqTrans (affine.eqTrans (gamma_argument_at_node A D j B hD).eqSymm)
  have p : Γ ⊢[PRAAx] le (factorClock a z₀ U (denominator d) (num 4)) g₀ :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have q : Γ ⊢[PRAAx] le (factorClock a z₁ U (denominator D) (num 4)) g₁ :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have native := factor_sample_argument_overlap a g₀ g₁ z₀ z₁ U U (denominator d) (denominator D)
    (num 4) (num 4) sourceGrid sourceOriginal same p q
  have stored := (TwistThetaOrdinaryTargetGamma.stored_gamma_at_target_for_parity t z Y h C b i j ht hb hi localOrd hj).andE₁
  have h4 : Γ ⊢[PRAAx] le one (num 4*t) := by ipra_pos with [ht]
  have budget : Γ ⊢[PRAAx] le (num 4*t) (unit a) :=
    le_trans (by ipra_le! using [accuracyDenominator,productError]) (binary_length_correct (accuracyDenominator t)).andE₁
  have both := distance_triangle_same _ _ _ _ _ _ h4 stored (distance_radius_mono_den h4 budget native)
  have paid := distance_radius_mono _ _ _ _ one (two*t) h4 (by ipra_pos with [ht]) (by ipra_le!) both
  have gammaClock : Γ ⊢[PRAAx] le (factorGammaClock h A D j B) g₁ :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have scaleClock : Γ ⊢[PRAAx] le (factorScaleClock h A D j B) g₁ := le_add_left _ _
  exact .andI (distance_congr (evaluate_congr (.eqRefl _) exactPoint) (.eqRefl _) (.eqRefl _) (.eqRefl _) paid)
    (factor_at_strip h A D j B g₁ g₁ hD hA hB hj gammaClock scaleClock)

theorem stored_gamma_at_rational (t z Y h C A D M : PTm n) (B : ZT n)
    (ht : Γ ⊢[PRAAx] le one t) (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le one M)
    (hA : Γ ⊢[PRAAx] le (two*A) (num 3*D)) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D))
    (wide : Γ ⊢[PRAAx] le h Y) :
    let a := binaryLength (accuracyDenominator t)
    let g := stripFactorObservation a h A D one B
    Γ ⊢[PRAAx] distanceBounded (evaluate (storedGamma t z Y C) (node A B D)) g one (two*t) ⋏
      lower g one (pw two (gammaExponent (factorHeight h))) :=
  stored_gamma_at_rational_for_parity t z Y h C A D M one B ht hD hM hA hB wide (le_refl one)

#print axioms gamma_argument_at_node
#print axioms stored_gamma_at_rational_for_parity
#print axioms stored_gamma_at_rational

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRationalTargetGamma
