import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalGap

/-! On an integral row the first two Gaussian radii are identical and the next radius is exactly three times as large. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalModes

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem offsets (N : PTm n) (b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] remainder b N ≐ zero) :
    Γ ⊢[PRAAx] (offset true N b zero ≐ N) ⋏ (offset false N b zero ≐ N) ⋏
      (offset true N b one ≐ N*odd one) := by
  have e := multiple N b hN hb
  have c : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero)) (-ZT.ofNat N) := by
    simp only [mode,stepIndex,ite_true]
    ipra_lc [wave,halfIndex] 2*ZT.toZ_eq e
  have x : Γ ⊢[PRAAx] ZT.eq (wave N b (mode false N b zero)) (ZT.ofNat N) := by
    simp only [mode,stepIndex,Bool.false_eq_true,ite_false]
    ipra_lc [wave,halfIndex] 2*ZT.toZ_eq e
  have y : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b one)) (-ZT.ofNat (N*odd one)) := by
    simp only [mode,stepIndex,ite_true]
    ipra_lc [wave,halfIndex,odd] 2*ZT.toZ_eq e
  exact .andI ((zabs_congr (ZT.toZ_eq c)).eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _)))
    (.andI ((zabs_congr (ZT.toZ_eq x)).eqTrans (zabs_ofNat _))
      ((zabs_congr (ZT.toZ_eq y)).eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _))))

theorem floor (q N c d : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one d) (hq : Γ ⊢[PRAAx] le (num 8*lowerDenominator c d) (unit q)) :
    Γ ⊢[PRAAx] lower (weight q N (two*N) c d) (num 7) (num 8*lowerDenominator c d) := by
  have h : Γ ⊢[PRAAx] le (c*(N*N)) (ceiling c d*(d*((two*N)*(two*N)))) :=
    le_congr (by unfold time odd; ipra_ring) (by unfold timeDenominator; ipra_ring)
      (mul_le_mul_right (N*N) (head_time c d hd))
  exact decay_floor q _ _ _ (den N d hN hd) h hq

theorem read (q N c d : PTm n) {x : PTm n} (e : Γ ⊢[PRAAx] x ≐ N) :
    Γ ⊢[PRAAx] weight q x (two*N) c d ≐ weight q N (two*N) c d := by
  ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,e,.eqRefl (two*N),.eqRefl c,.eqRefl d] using [subst_weight]

#print axioms offsets
#print axioms floor
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalModes
