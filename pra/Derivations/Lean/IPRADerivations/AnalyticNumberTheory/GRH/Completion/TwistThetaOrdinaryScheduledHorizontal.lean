import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryHorizontalBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredMellinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStripHorizontalInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPlainNativeHead

/-! The ordinary horizontal input follows on the scheduled strip from
the original detector and the absolute finite plain head bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryScheduledHorizontal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open RectangularGridIndex (column last row)
open TwistChoiceSelection (parameters)
open TwistThetaCommonChartMesh (common_denominator detector_refinement_positive)
open TwistThetaCommonChartSchedule (columns appendedColumns)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaGammaStripChart (radius)
open TwistThetaOrdinaryAmplitudes (plainBody plain_unit_amplitudes)
open TwistThetaOrdinaryHorizontalBudget (initial_rows_budget)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaOrdinaryStoredMellinBounds (storedPlainPrefix stored_mellin_bounds_of_prefix)
open TwistThetaOrdinaryStoredResidual (storedResidual)
open TwistThetaOrdinaryStripHorizontalInput (horizontal_input_of_unmarked)
open TwistThetaOrdinaryUniformRight (lowerTime uniformSchedule storedLogCap storedPolynomials)
open TwistThetaPlainNativeHead (stored_head_norm)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaRightMellinPolynomial (logCap)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (denominator denominator_positive height imaginaryNumerator width)
open TwistThetaStripHorizontalBoundary (horizontalCap)
open TwistThetaStripMollifierVertex (indexed_vertex phaseNumerator phaseDenominator)
open TwistThetaStripNormalizationSchedule (stripHeight dampingDenominator)
open TwistThetaWidthRefinedScores (widthPrecision)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 850000 in
private theorem indexed_head_cap (d q g W h z C b i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (q*W) g h) b))) :
    let t := pw (q*W) g
    let Y := stripHeight (q*W) g h
    Γ ⊢[PRAAx] bounded (evaluate (storedPlainPrefix d t z Y C) (gridPoint Y b i)) (num 6*t*t*Y) one := by
  intro t Y
  let J := uniformSchedule t z Y C
  let E := J.lowerTimeDenominator
  let N := J.columns
  let K := meshFactor t (coefficientCutoff t)
  let R := J.detectorRefinement
  let V := J.timeDenominator
  let S := pred (K*R)
  let r := J.rowClock
  let D := denominator b
  let B := phaseDenominator D
  let w := phaseNumerator (column (width b) i) D (imaginaryNumerator Y b (row (width b) i))
  ipra_rcases indexed_vertex Y b i hb hi as ⟨⟨_, low, _, disk⟩, readPoint⟩
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have hE : Γ ⊢[PRAAx] le one E := by
    change Γ ⊢[PRAAx] le one (lowerTime t Y)
    ipra_le! using [lowerTime]
  have hN : Γ ⊢[PRAAx] le one N := by
    change Γ ⊢[PRAAx] le one (columns t (accuracyDenominator t))
    ipra_pos with [ht] using [columns, coefficientCutoff]
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hMesh : Γ ⊢[PRAAx] le one J.eulerPanels := GaussianCompactRiemannName.mesh_positive _ _ _
  have hR : Γ ⊢[PRAAx] le one R := detector_refinement_positive N E J.meshDemand J.eulerPanels hE hMesh
  have readV : Γ ⊢[PRAAx] V ≐ (t*K)*R := common_denominator N E t K J.meshDemand J.eulerPanels
  have hKR : Γ ⊢[PRAAx] le one (K*R) := by ipra_pos with [hK, hR]
  have hV : Γ ⊢[PRAAx] le one V := by
    exact le_congr (.eqRefl _) readV.eqSymm (by ipra_pos with [ht, hK, hR])
  have below : Γ ⊢[PRAAx] le S (K*R) := by
    exact le_congr (.eqRefl _) (Common.pos_of_one_le hKR).eqSymm (le_succ_self S)
  have fit : Γ ⊢[PRAAx] le (t*S) V :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] t*(K*R) ≐ (t*K)*R).eqTrans readV.eqSymm)
      (mul_le_mul_left t below)
  have short : Γ ⊢[PRAAx] le S V :=
    le_trans (le_congr (one_mul S) (.eqRefl _) (mul_le_mul_right S ht)) fit
  have hB : Γ ⊢[PRAAx] le one B := by
    ipra_pos with [denominator_positive b hb] using [D, B, phaseDenominator]
  have logs : Γ ⊢[PRAAx] le (logCap S V) (storedLogCap t J) := le_add_right _ _
  have diskM := bounded_radius_mono_one (le_add_right (radius Y) one) disk
  have cap := stored_head_norm plainBody S N d V r zero z (radius Y+one) (storedLogCap t J) r w (radius Y) B
    hN hV short hB (plain_unit_amplitudes N zero) low diskM logs
  let A := num 6*t*t*Y
  have budget : Γ ⊢[PRAAx] le (num 5*(N*N)*S) (A*t*S) :=
    mul_le_mul_right S (initial_rows_budget q g h W hq hg scheduled)
  have paid : Γ ⊢[PRAAx] le ((num 5*S*(N*N))*one) (A*V) := by
    have first : Γ ⊢[PRAAx] le ((num 5*S*(N*N))*one) (A*(t*S)) :=
      le_congr (by ipra_ring) (by ipra_ring) budget
    exact le_trans first (mul_le_mul_left A fit)
  have bound := bounded_radius_mono _ _ _ _ _ hV (le_refl one) paid cap
  exact GaussianRationalReciprocal.bound_congr (evaluate_congr (.eqRefl (storedPlainPrefix d t z Y C)) readPoint)
    (.eqRefl A) (.eqRefl one) bound

set_option maxHeartbeats 650000 in
/-- The horizontal residual input at the exact scheduled strip height
needs only the original width guard and unmarked test. -/
theorem horizontal_input_at_scheduled_width (d q a g W s p₀ z h b i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (q*W))
    (hg : Γ ⊢[PRAAx] le one g) (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) g))
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (q*W) g h) b)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q g W s p₀ z)) ≐ zero) :
    let Y := stripHeight (q*W) g h
    let t := pw (q*W) g
    let C := (q*W)*(q*W)+num 3
    let atEdge := (row (width b) i ≐ zero) ⋎ (row (width b) i ≐ height Y b)
    Γ ⊢[PRAAx] atEdge ⟶ bounded (evaluate (storedResidual d t z Y C) (gridPoint Y b i)) (horizontalCap (q*W) g h) one := by
  intro Y t C atEdge
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have base : Γ ⊢[PRAAx] le (q*W) t :=
    le_congr (pw_one _) (.eqRefl _) (pw_le_pw_exp (le_trans Common.one_le_two size) hg)
  have small : Γ ⊢[PRAAx] le (num 3) (t*t) := by
    have h2 : Γ ⊢[PRAAx] le two t := le_trans (by ipra_le!) large
    exact le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 3) (two*two)) (sq_le_sq h2)
  have hY : Γ ⊢[PRAAx] le one Y := by
    ipra_pos with [pw_one_le ht (num 5)] using [Y, stripHeight, dampingDenominator]
  have capC : Γ ⊢[PRAAx] le C (two*(t*t)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (sq_le_sq base) small)
  have payment : Γ ⊢[PRAAx] le (num 6*t*t*Y+C) (num 8*t*t*Y) := by
    have grow : Γ ⊢[PRAAx] le (two*(t*t)) ((two*(t*t))*Y) :=
      le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ hY)
    exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left _ (le_trans capC grow))
  have headBound := indexed_head_cap d q g W h z C b i hq hg scheduled large hb hi
  have bounds := (stored_mellin_bounds_of_prefix d q a g W s p₀ z Y b i (num 6*t*t*Y)
    hq hW size large hb hi clock₀ off) headBound
  have full := bounded_radius_mono_one payment bounds.andE₁
  exact (horizontal_input_of_unmarked d q a g W s p₀ z h b i hq hW size hg large hb hi clock₀ off)
    (.impI full.wk)

#print axioms horizontal_input_at_scheduled_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryScheduledHorizontal
