import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalSquare
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! A phase within a sixth of a turn has a large sum with one. The exact quadratic identity for the half-angle chord avoids any trigonometric sign assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 265000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalSum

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem phase (p h r : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hr : Γ ⊢[PRAAx] le r h) (hp : Γ ⊢[PRAAx] le (phaseClock n) p) :
    Γ ⊢[PRAAx] lower (rootSample p h r) (num 93) (num 100) :=
  phase_bound p h r _ _ hh hr (by ipra_le!) (by ipra_le 808) hp

private theorem estimate (z w : PTm n)
    (hz : Γ ⊢[PRAAx] lower z (num 93) (num 100))
    (hc : Γ ⊢[PRAAx] distanceBounded z qone (num 9) (num 10))
    (hw : Γ ⊢[PRAAx] distanceBounded (qmul z z) w one (num 1000)) :
    Γ ⊢[PRAAx] lower (qadd qone w) (num 1049) (num 1000) := by
  have hD : Γ ⊢[PRAAx] le one (num 1000) := by ipra_le!
  have h10 : Γ ⊢[PRAAx] le one (num 10) := by ipra_le!
  have h100 : Γ ⊢[PRAAx] le one (num 100) := by ipra_le!
  have x := product_lower (radiusPoint two one) z two one _ _ (le_refl _) h100
    (TerminalVacuumJacobiSigmaPhaseFloor.radius_floor two one (le_refl _)) hz
  have sq := bounded_product _ _ _ _ _ _ h10 h10 hc hc
  have cost := bounded_radius_mono _ _ _ (num 810) _ (Common.one_le_mul _ _ h10 h10) hD
    (by ipra_le!) sq
  have eq : Γ ⊢[PRAAx] qsub (qmul (radiusPoint two one) z) (qadd qone w) ≐
      qsub (qsub (qmul z z) w) (qmul (qsub z qone) (qsub z qone)) := by
    ipra_gauss_eq using [radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]
  have error := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (MetricTactics.bounded_difference_same hD hw cost)
  exact lower_after_error _ _ _ _ _ (by ipra_le!) hD
    (lower_mono _ _ _ _ _ (Common.one_le_mul _ _ (le_refl _) h100) hD (by ipra_le!) x) error

theorem arc (p h r : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (hr : Γ ⊢[PRAAx] le (num 6*r) h) (hp : Γ ⊢[PRAAx] le (TerminalVacuumJacobiNormalizer.phaseFloor n) p) :
    Γ ⊢[PRAAx] lower (qadd qone (rootSample p h r)) (num 1049) (num 1000) := by
  have t : Γ ⊢[PRAAx] le r h := le_trans (by ipra_le!) hr
  have late : Γ ⊢[PRAAx] le (num 552) p := le_trans (le_add_left _ _) hp
  have hE := Common.one_le_mul _ _ Common.one_le_two hh
  have hq : Γ ⊢[PRAAx] le r (two*h) := le_trans t (by ipra_le!)
  exact estimate _ _ (phase p _ r hE hq (le_trans (le_add_right _ _) hp))
    (TerminalVacuumJacobiSigmaHorizontalSquare.half p h r hh hr late) (square p h r hh t late)

#print axioms phase
#print axioms arc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalSum
