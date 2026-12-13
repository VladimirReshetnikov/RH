import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalModes

/-! Exclude the horizontal three-mode obstruction at the actual Gaussian and phase clocks on any signed integral row. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalConflict

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalHorner (qmul qadd qmul_canonical ofGaussian_represents)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel)
open GaussianDominantPairAlgebra (radiusPoint)
open CharacterRootObservation (rootSample phaseInput)
open CharacterRootPhaseArithmetic (phaseInput_scale_order)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_product_nonwrapped_of_order)
open TerminalVacuumJacobiSigmaBandPhase (phase_bound)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open CharacterRootObservation (subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianDominantPairAlgebra (radius_bounded)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiSigmaHorizontalQuarter (chord)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalLowerOrder (lower_mono)
open TerminalVacuumJacobiSigmaHorizontalSquare (square)
open TerminalVacuumJacobiSigmaHorizontalSum (arc phase)
open TerminalVacuumJacobiNormalizer (phaseFloor)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open TerminalVacuumSignedPhaseMod (same_residue)
open TerminalVacuumSignedPhaseAdd (budget phase_product)
open private reduced_natural from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean quotient)
open TerminalVacuumJacobiSigmaBandOrbit (band)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaHorizontalArc (root)
open TerminalVacuumJacobiSigmaDyadicRemainder (multiple)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex phaseOrder phaseIndex order_positive)
open CharacterHalfTurnReadback (halfTurnClock)
open GaussianRootSchedule (binary_length_correct)
open TerminalVacuumJacobiSigmaPeakSeparation (threshold precision clock)
open TerminalVacuumJacobiSigmaHorizontalAngles (index align)
open TerminalVacuumJacobiSigmaPeakRotate (error)
open private lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)
open TerminalVacuumJacobiSigmaPeakWave (offset)
open TerminalVacuumJacobiSigmaPeakWindow (center adjacent main)
open TerminalVacuumJacobiOriginSchedule (ceiling lowerDenominator head_time)
open TerminalVacuumJacobiOrigin (odd time timeDenominator)
open TerminalVacuumJacobiOriginFloor (decay_floor)
open TerminalVacuumJacobiNormalizer (gaussianClock tailClock)
open TerminalVacuumJacobiSummand (sample)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open private den from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSample
open private late_mono from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer
open TerminalVacuumJacobiSigmaHorizontalModes (offsets)
open TerminalVacuumJacobiSigmaHorizontalPair (phases)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem separation (p q B c d L : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (clock (two*B) c d) p)
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d L) (unit q))
    (hb : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero)
    (ha : Γ ⊢[PRAAx] band (two*B) a)
    (hs : Γ ⊢[PRAAx] bounded (main p q (two*B) c d (halfAddress B a) b) (num 75)
      (num 128*lowerDenominator c d)) :
    Γ ⊢[PRAAx] le one zero := by
  let N := two*B
  let x := halfAddress B a
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have h := offsets N b hN hb
  have g := TerminalVacuumJacobiSigmaHorizontalModes.floor q N c d hN hd (le_trans (le_add_left _ _) hq)
  have phi := phases p B c d a b hB hb ha hp
  have ph : Γ ⊢[PRAAx] le (phaseFloor n) p := le_trans (le_add_right _ _) hp
  have late : Γ ⊢[PRAAx] le (num 552) p := le_trans (le_add_left _ _) ph
  have tail := le_trans (late_mono c d zero L (zero_le _)) (le_trans (le_add_right _ _) hq)
  have far := TerminalVacuumJacobiSigmaPeakSample.far p q N c d zero x b (mode true N b one)
    hN hd hc late tail (le_congr (.eqRefl _) h.andE₂.andE₂.eqSymm (le_refl _))
  have hz := bound_congr (.eqRefl _) (.eqRefl _)
    ((congrMul (.eqRefl _) (pw_zero _)).eqTrans (Common.mul_one_right _)) far
  refine TerminalVacuumJacobiSigmaHorizontalGap.conflict _ _ _ _ _ (lower_den_positive c d) g phi hz ?_
  refine bound_congr ?_ (.eqRefl _) (.eqRefl _) hs
  exact qadd_congr (qmul_congr (TerminalVacuumJacobiSigmaHorizontalModes.read q N c d h.andE₁) (.eqRefl _))
    (qadd_congr (qmul_congr (TerminalVacuumJacobiSigmaHorizontalModes.read q N c d h.andE₂.andE₁)
      (.eqRefl _)) (.eqRefl _))

#print axioms separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalConflict
