import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalAngles

/-! The dominant horizontal phase pair has norm at least 974/1000 at the very clock in the three-mode cancellation test. -/

set_option autoImplicit false
set_option maxHeartbeats 205000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalPair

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem payment (c d : PTm n) :
    Γ ⊢[PRAAx] le (budget*num 1000) (unit (precision c d)) := by
  have e : Γ ⊢[PRAAx] le (two*budget) error := by unfold error; ipra_le!
  have h : Γ ⊢[PRAAx] le (num 1000) (two*(num 6*threshold c d)) := by
    unfold threshold
    ipra_le 1536*sl (lower_den_positive (Γ := Γ) c d)+536
  exact le_trans (mul_le_mul_left _ h) (le_trans
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (num 6*threshold c d) e))
    (binary_length_correct _).andE₁)

theorem phases (p B c d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero)
    (ha : Γ ⊢[PRAAx] band (two*B) a)
    (hp : Γ ⊢[PRAAx] le (clock (two*B) c d) p) :
    let P := phaseOrder (two*B)
    Γ ⊢[PRAAx] lower (qadd (root p P (index true B a b)) (root p P (index false B a b)))
      (num 974) (num 1000) := by
  intro P
  let x := index false B a b
  let y := index true B a b
  let t := precision c d
  have hP := order_positive (two*B) (Common.one_le_mul _ _ Common.one_le_two hB)
  have hs : Γ ⊢[PRAAx] le (phaseFloor n) p := le_trans (le_add_right _ _) hp
  have hl : Γ ⊢[PRAAx] le (halfTurnClock P t) p := le_trans (le_add_left _ _) hp
  have ht : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p :=
    le_trans (add_le_add_right _ (le_trans (le_add_right _ _) (le_add_right _ _))) hl
  have h := payment (Γ := Γ) c d
  refine .orE (align B a b hB hb ha) ?_ ?_
  · have eq : Γ ⊢[PRAAx] qadd (root p P x) (root p P y) ≐ qadd (root p P y) (root p P x) := by
      ipra_gauss_eq
    exact lower_congr eq.wk (.eqRefl _) (.eqRefl _)
      (TerminalVacuumJacobiSigmaHorizontalArc.pair p P t _ x y _ hP.wk Prf.hyp0.andE₁
        hs.wk ht.wk h.wk Prf.hyp0.andE₂)
  · exact TerminalVacuumJacobiSigmaHorizontalArc.pair p P t _ y x _ hP.wk Prf.hyp0.andE₁
      hs.wk ht.wk h.wk Prf.hyp0.andE₂

#print axioms payment
#print axioms phases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalPair
