import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalPair

/-! The two dominant phases with their common Gaussian weight cannot be cancelled by the third mode and the fixed three-mode allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalGap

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
open GaussianRationalLowerOrder (lower_upper_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conflict (A g u v z : PTm n)
    (hA : Γ ⊢[PRAAx] le one A)
    (hg : Γ ⊢[PRAAx] lower g (num 7) (num 8*A))
    (hu : Γ ⊢[PRAAx] lower (qadd u v) (num 974) (num 1000))
    (hz : Γ ⊢[PRAAx] bounded z one (num 4*A))
    (h : Γ ⊢[PRAAx] bounded (qadd (qmul g u) (qadd (qmul g v) z)) (num 75) (num 128*A)) :
    Γ ⊢[PRAAx] le one zero := by
  have hD := Common.one_le_mul (num 128) _ (by ipra_le!) hA
  have h8 := Common.one_le_mul (num 8) _ (by ipra_le!) hA
  have h1000 : Γ ⊢[PRAAx] le one (num 1000) := by ipra_le!
  have cost := bounded_radius_mono _ _ _ (num 32) _ (Common.one_le_mul _ _ (by ipra_le!) hA)
    hD (by ipra_le!) hz
  have upper := MetricTactics.bounded_difference_same hD h cost
  have eq : Γ ⊢[PRAAx] qmul g (qadd u v) ≐ qsub (qadd (qmul g u) (qadd (qmul g v) z)) z := by
    ipra_gauss_eq
  have floor := product_lower _ _ _ _ _ _ h8 h1000 hg hu
  have bad := lower_upper_order _ _ _ _ _ (Common.one_le_mul _ _ h8 h1000)
    hD (lower_congr eq (.eqRefl _) (.eqRefl _) floor) upper
  ipra_le sl bad+16704*sl hA+16703

#print axioms conflict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalGap
