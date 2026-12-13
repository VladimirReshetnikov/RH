import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaVerticalLaw
import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialLinearRemainder

/-! For an angular difference of at most a sixth of a turn, the root at a quarter of that angle is within 4/9 of one at every finite clock. -/

set_option autoImplicit false
set_option maxHeartbeats 208000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalQuarter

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
open ComplexLogarithmRemainder (normSq normSq_code)
open private phaseNumerator phaseSlope from IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseArithmetic

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem input (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le (num 6*r) h) :
    Γ ⊢[PRAAx] bounded (phaseInput p (num 4*h) r) one (num 3) := by
  let E := num 4*h
  have hE := Common.one_le_mul (num 4) _ (by ipra_le!) hh
  have hn : Γ ⊢[PRAAx] normSq (phaseNumerator r) ≐ (two*r)*(two*r) := by
    apply deriveNat
    rw [phaseNumerator,normSq_code]
    simp only [ZT.toZ_ofNat]
    ipra_simps
    ring
  have hs : Γ ⊢[PRAAx] bounded (phaseSlope E r) (two*r) E :=
    GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hE hE
      (ofGaussian_represents _ _ hE)
      (le_congr (congrMul (.eqRefl _) hn.eqSymm) (mul_comm _ _) (le_refl _))
  have pi := CharacterPiRadius.piSample_bounded (Γ := Γ) (p+num 3)
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hE (le_refl _)) (by ipra_le!)
    (by ipra_le 4*sl hr) (bounded_product _ _ _ _ _ _ hE (le_refl _) hs pi)

theorem chord (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le (num 6*r) h) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p (num 4*h) r) qone (num 4) (num 9) := by
  let q := phaseInput p (num 4*h) r
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical q := qmul_canonical _ _
  have b := input p h r hh hr
  have t : Γ ⊢[PRAAx] le one (num 3) := by ipra_le!
  have s : Γ ⊢[PRAAx] le one (num 9) := by ipra_le!
  have raw := GaussianExponentialLinearRemainder.original_finite_linear_remainder q one (num 3)
    (num 21+p) t t b hc (by ipra_le!)
  have left := distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (by ipra_ring :
    Γ ⊢[PRAAx] num 3*num 3 ≐ num 9) raw
  have lin : Γ ⊢[PRAAx] distanceBounded (qadd qone q) qone one (num 3) :=
    bound_congr (qadd_sub_cancel qone q hc).eqSymm (.eqRefl _) (.eqRefl _) b
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ s left
      (distance_radius_mono _ _ _ _ (num 3) _ t s (by ipra_le!) lin))

#print axioms input
#print axioms chord

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalQuarter
