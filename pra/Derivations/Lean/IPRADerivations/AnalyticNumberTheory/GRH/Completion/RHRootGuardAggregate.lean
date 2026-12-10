import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAggregate

/-!
# The literal Perron aggregate of a report from the principal average bound

`RetainedCharacterPerronAggregate.certified_report_literal_average_retained` bounds the aggregate

  `Σ_{nonprincipal χ} (sampled average of χ) + (principal row)`

of a report about the pole centre, from the accepted retained ordinals
(`reportOrdinalsAccepted n₀ y q`) and the left certificate bit `leftCertificateBit q n₀ y = 1`.
The bit is used once, to bound the principal sample about the pole centre. This module proves the
same statements from that bound, `RHRootGuardAverage.principalAverageBound n₀ y q`:

* `character_average_of_bound` (`certified_report_character_average`);
* `literal_average_retained_of_bound` (`certified_report_literal_average_retained`).

Not proved: `principalAverageBound n₀ y q` (hypothesis `hprin`) and `reportOrdinalsAccepted n₀ y q`
(hypothesis `hord`).
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardAggregate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianScalarExponentialProductTail (sum_bound)
open CountedGridResolutionTerm (majorantT)
open NonprincipalReportGridAcceptance (nonprincipalAt)
open OneSidedReportScaleTerms (reportHT reportJT reportLT subst_reportHT subst_reportJT subst_reportLT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open QuarticTaylorBudgets (subst_strictBinaryLength)
open RetainedNonprincipalReportAverageAlignment (certified_report_average_bound)
open RetainedRightContourValueTransfer (valueClock subst_weightNumerator)
open RetainedRightScheduledEulerQuotient (observationPrecision subst_observationPrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalHorner (qadd qzero canonical subst_qadd positive_product ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (columnSumBody)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qzero_add)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GeneratedExponentTables (block count subst_count)
open PrimePowerCutoffTable (retainedCount cutoffTable shift_retainedCount shift_cutoffTable)
open ComparatorHarmonicProgressions (harmonicWeight)
open RetainedCharacterHarmonicSum (weightedData subst_weightedData)
open RetainedCharacterHarmonicFubini (matrixBody characterFirst character_first_against_progression)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterHarmonicCutoffReadback
  (sampled_average_against_character_row sampled_average_against_character_row_retained
    principalHarmonicData subst_principalHarmonicData principalHarmonicBody principalHarmonicCoefficient
    principal_harmonic_body_at principal_harmonic_cutoff_readback)
open RetainedPrincipalMixedPerronAverage
  (sampled_average_against_cutoff_sum sampled_average_against_retained_cutoff_sum)
open RetainedComparatorHarmonicCutoff (rowErrorNumerator rowErrorDenominator subst_rowErrorNumerator
  subst_rowErrorDenominator row_error_denominator_positive principal_coefficient_against_harmonic)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedPrimePowerEulerName (clock subst_clock charClock subst_charClock)
open RetainedPrimePowerCoefficients (coefficientData subst_coefficientData coefficientBody indicator)
open RetainedPrimeAverageUnsmoothing (smoothed cutoff subst_windowData)
open StandardGaussianFiniteFolds (naturalPoint)
open RetainedCharacterPerronAggregate (nonprincipalAverageSum principalRow reportOrdinalsAccepted
  nonprincipalReportObservation principalRetainedRowError certified_nonprincipal_average_sum
  sampled_principal_against_harmonic_row_retained)
open RHRootGuardAverage (principalAverageBound)

open private reportRadius literal_average_of_retiming from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAggregate

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The full sum of sampled character averages is close to the principal pole centre, from the
bound of the principal sample. -/
theorem character_average_of_bound (v n₀ y q H : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hny : Γ ⊢[PRAAx] le n₀ y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hprin : Γ ⊢[PRAAx] principalAverageBound n₀ y q)
    (hord : Γ ⊢[PRAAx] reportOrdinalsAccepted n₀ y q) :
    let h := reportHT y
    let J := reportJT q y
    let L := reportLT n₀
    let s := nonprincipalReportObservation v q y H
    let p := RetainedPrincipalFiniteEulerSchedule.sampleClock q J L
    let nonprincipal := nonprincipalAverageSum s y h q
    let principal := RetainedPrincipalMixedPerronAverage.sampledAverage q p y h
    Γ ⊢[PRAAx] distanceBounded (qadd nonprincipal principal) (RetainedPrincipalPoleCenter.center y h)
      ((num 5637*count q+num 5638)*reportRadius n₀ y) one := by
  intro h J L s p nonprincipal principal
  let C := RetainedPrincipalPoleCenter.center y h
  let R := reportRadius n₀ y
  have hn : Γ ⊢[PRAAx] bounded nonprincipal (count q*(num 5637*R)) one :=
    certified_nonprincipal_average_sum v n₀ y q H hn₀ (le_trans hn₀ hny) hyn hq hqn hv hWin hH hord
  have hp : Γ ⊢[PRAAx] distanceBounded principal C (num 5638*R) one := hprin
  have hc : Γ ⊢[PRAAx] canonical C := ofGaussian_canonical _ _ Common.one_le_two
  have joined := GaussianNameArithmetic.sum_distance nonprincipal qzero principal C
    (count q*(num 5637*R)) (num 5638*R) one (le_refl one)
    ((distance_zero_iff _ _ _ (le_refl one)).iffMpr hn) hp
  exact distance_congr (.eqRefl _) (qzero_add _ hc) (by ipra_ring) (.eqRefl _) joined

/-- The literal aggregate of a report, with the finite principal retiming charged at the exact
active cutoff count, from the bound of the principal sample. -/
theorem literal_average_retained_of_bound (v n₀ y q H X D : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hny : Γ ⊢[PRAAx] le n₀ y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y)))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hprin : Γ ⊢[PRAAx] principalAverageBound n₀ y q)
    (hord : Γ ⊢[PRAAx] reportOrdinalsAccepted n₀ y q)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hyX : Γ ⊢[PRAAx] le y X) :
    let h := reportHT y
    let s := nonprincipalReportObservation v q y H
    let p := RetainedPrincipalFiniteEulerSchedule.sampleClock q (reportJT q y) (reportLT n₀)
    let E := rowErrorDenominator p X D
    let R := (num 5637*count q+num 5638)*(succ (isqrt y)*(reportLT n₀*reportLT n₀))
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (RetainedPrincipalPoleCenter.center y h) (principalRetainedRowError p y h X D+R*E) E := by
  intro h s p E R
  have hh := (RetainedCrossedRootReportScale.report_smoothing_guards y (le_trans hn₀ hny)).andE₁
  exact literal_average_of_retiming _ _ _ _ R _ E (row_error_denominator_positive p X D hX hD)
    (sampled_principal_against_harmonic_row_retained s p y h q X D hh hX hD hyX)
    (character_average_of_bound v n₀ y q H hn₀ hny hyn hq hqn hv hWin hH hprin hord)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardAggregate
