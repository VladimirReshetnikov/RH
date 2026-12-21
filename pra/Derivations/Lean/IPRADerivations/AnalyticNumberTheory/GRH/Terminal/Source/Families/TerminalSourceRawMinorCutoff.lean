import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianNormPowerDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawRestrictedMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMinorGaussianHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowMinorDenominator

/-!
# Denominator cutoff for the norm of the selected source minor

Read the common scale from the exact restricted table. A maximal minor is
cleared by one power of this scale per column. Its squared norm and arbitrary
nonnegative powers of that norm then have a computed strict denominator bound.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawMinorCutoff

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalCommonDenominator (hasDen)
open GaussianRationalMetric (qnormSq)
open GaussianRationalPivotRowBasis (pivotRows)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap right_map_shape)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianScalarDeterminantDenominator (tableLcmDen table_lcm_den_positive)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (denominatorOf numeratorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (powerCaps numeratorProduct denominatorProduct)
open TerminalMinorGaussianHeight (chargeBounds retained_minor_finite_height)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalMinorInertPrimeValuation (retainedMinor)
open TerminalRowMinorDenominator (selected_minor_has_lcm_den)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon)
open TerminalSourceRawGridGram (rawSourceGrid)
open TerminalSourceRawRestrictedMinor (supportedMinorIndex raw_source_grid_restricted_minor)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.GaussianNormPowerDenominator (norm_power_denominator_cutoff)

/-- A live minor is cleared at the actual table's lcm to the number of columns. -/
@[deprecated_arg hj _hj (since := "2026-12-21")]
theorem supported_minor_has_lcm_den (A R N j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hR : Γ ⊢[PRAAx] le one R) (_hj : Γ ⊢[PRAAx] lt j (pw R N)) :
    Γ ⊢[PRAAx] hasDen (retainedMinor A R N j) (pw (tableLcmDen A) N) :=
  selected_minor_has_lcm_den A R N j hA hR

/-- The selected source minor supplies the literal denominator cutoff on the exact restricted matrix. -/
theorem raw_source_minor_norm_cutoff (D U P r c S : PTm n)
    (hR : Γ ⊢[PRAAx] le one (length (familyAt P (succ r) c))) :
    let R := length (familyAt P (succ r) c)
    let V := succ (rawCoefficientHorizon D U P r c)
    let B := rawSourceGrid D U P r c
    let N := rank B R V
    let A := rightMap B (transpose (pivotRows B R V) N V) R V N
    let j := supportedMinorIndex A R N
    let E := pw (tableLcmDen A) N
    Γ ⊢[PRAAx] lt (denominatorOf (power (qnormSq (retainedMinor A R N j)) S)) (succ (pw (E * E) S)) := by
  intro R V B N A j E
  exact norm_power_denominator_cutoff (retainedMinor A R N j) E S (pw_one_le (table_lcm_den_positive A) N)
    (selected_minor_has_lcm_den A R N j (right_map_shape _ _ _ _ _) hR)

/-- The selected source minor enters the finite height inequality at its computed cutoff.
The charge table and archimedean comparison refer to that same minor. -/
theorem raw_source_minor_finite_height (D U P r c S T Ucap Vcap : PTm n)
    (hR : Γ ⊢[PRAAx] le one (length (familyAt P (succ r) c))) :
    let R := length (familyAt P (succ r) c)
    let V := succ (rawCoefficientHorizon D U P r c)
    let B := rawSourceGrid D U P r c
    let N := rank B R V
    let A := rightMap B (transpose (pivotRows B R V) N V) R V N
    let j := supportedMinorIndex A R N
    let E := pw (tableLcmDen A) N
    let C := succ (pw (E * E) S)
    let q := retainedMinor A R N j
    (Γ ⊢[PRAAx] chargeBounds q T C S) →
    (Γ ⊢[PRAAx] le (Vcap * zabs (numeratorOf (power (qnormSq q) S)))
      (Ucap * denominatorOf (power (qnormSq q) S))) →
    (Γ ⊢[PRAAx] le (Vcap * denominatorProduct (powerCaps T C two) C)
      (Ucap * numeratorProduct (powerCaps T C two) C)) := by
  intro R V B N A j E C q charges archimedean
  have found := raw_source_grid_restricted_minor (Γ := Γ) D U P r c
  exact retained_minor_finite_height A R N j T C S Ucap Vcap found.andE₂.andE₁
    (raw_source_minor_norm_cutoff D U P r c S hR) charges archimedean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawMinorCutoff
