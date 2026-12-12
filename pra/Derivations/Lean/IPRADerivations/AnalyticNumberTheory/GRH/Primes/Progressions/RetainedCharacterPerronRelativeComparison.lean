import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronTwoCutoffBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The actual independently scheduled Perron aggregates recover the
signed harmonic progression gap at a relative character clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronRelativeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ComparatorHarmonicProgressions (harmonicUnit harmonicWeight)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRadiusIntegerGap (scaled_radius_gap)
open GaussianReconstructionRoots (distance_triangle)
open GammaEulerMesh (factorial_positive)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT)
open PrimePowerCutoffTable (retainedCount)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open RetainedCharacterHarmonicFubini (characterFirst character_first_against_progression_relative)
open RetainedCharacterPerronAggregate (rowBudget average_sum_against_character_first nonprincipalReportObservation)
open RetainedCharacterPerronTwoCutoff (perronValue two_cutoff_distance_of_comparisons)
open RetainedCharacterPerronTwoCutoffBudget (relativeOrthogonalityClock relative_orthogonality_payment report_relative_column_clocks)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator row_error_denominator_positive)
open RetainedComparatorHarmonicRetiming (comparator_harmonic_geometry)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedPrimePowerEulerName (clock charClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev rowNumerator (s y h q X D : PTm n) : PTm n := count q*rowBudget s y h X D
private abbrev rowDenominator (s X D : PTm n) : PTm n := num 64*rowErrorDenominator (clock s) X D

private theorem row_denominator_positive (s X D : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (rowDenominator s X D) :=
  by ipra_pos [row_error_denominator_positive (clock s) X D hX hD]

private theorem against_progression_of_rows (s y h q X D r A E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hyX : Γ ⊢[PRAAx] le y X) (hE : Γ ⊢[PRAAx] le one E)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q r)) (charClock s))
    (rows : Γ ⊢[PRAAx] distanceBounded (perronValue s y h q X D)
      (characterFirst q (charClock s) y (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D)) A E) :
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let C := succ (count q)
    Γ ⊢[PRAAx] distanceBounded (perronValue s y h q X D) (radiusPoint (C*harmonicWeight M F y q) F)
      (A*pw two r+(retainedCount y*(succ (blog X)*C))*E) (E*pw two r) :=
  distance_triangle _ _ _ _ _ _ _ hE (unit_positive r) rows
    (character_first_against_progression_relative q (charClock s) y _ _ r X hq hyX hc)

/-- A literal Perron aggregate at its own observation compares to the
exact comparator progression numerator at relative character precision. -/
theorem perron_value_against_progression_relative (s y h q X D r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le one X)
    (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q r)) (charClock s)) :
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let E := rowDenominator s X D
    let C := succ (count q)
    Γ ⊢[PRAAx] distanceBounded (perronValue s y h q X D) (radiusPoint (C*harmonicWeight M F y q) F)
      (rowNumerator s y h q X D*pw two r+(retainedCount y*(succ (blog X)*C))*E) (E*pw two r) :=
  against_progression_of_rows s y h q X D r _ _ hq hyX (row_denominator_positive s X D hX hD) hc
    (average_sum_against_character_first s y h q X D hq hh hX hD hyX)

/-- Two independent finite-row payments and the centered analytic payment
give the signed gap with one harmonic unit reserved for character orthogonality. -/
theorem harmonic_gap_of_relative_reserved_pair_of_paid_rows (s₁ s₂ y h₁ h₂ q D A B T₀ T₁ T₂ T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc₁ : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q (relativeOrthogonalityClock y))) (charClock s₁))
    (hc₂ : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q (relativeOrthogonalityClock y))) (charClock s₂))
    (center : let X := two*y
      let small := perronValue s₁ y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s₂ X h₂ q X D) (qadd small small) A B)
    (analytic : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T₀*U))))
    (rows₁ : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s₁ y h₁ q X D)
        (characterFirst q (charClock s₁) y (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D))
        (succ (count q)*(T₁*U)) F)
    (rows₂ : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s₂ X h₂ q X D)
        (characterFirst q (charClock s₂) X (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D))
        (succ (count q)*(T₂*U)) F)
    (allowance : Γ ⊢[PRAAx] le (T₀+two*T₁+T₂+one) T) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T := by
  let X := two*y
  let r := relativeOrthogonalityClock y
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let U := harmonicUnit X D
  let C := succ (count q)
  let R := pw two r
  let P := F*R
  let w := succ (blog X)*C
  let K := retainedCount X+two*retainedCount y
  let small := perronValue s₁ y h₁ q X D
  let large := perronValue s₂ X h₂ q X D
  let e₁ := (C*(T₁*U))*R+(retainedCount y*w)*F
  let e₂ := (C*(T₂*U))*R+(retainedCount X*w)*F
  have hyX : Γ ⊢[PRAAx] le y X := by ipra_le! using [X]
  have hF := factorial_positive (Γ := Γ) L
  have hR := unit_positive (Γ := Γ) r
  have hP : Γ ⊢[PRAAx] le one P := by ipra_pos [hF, hR] using [P]
  have side₁ := against_progression_of_rows s₁ y h₁ q X D r (C*(T₁*U)) F hq hyX hF hc₁ rows₁
  have side₂ := against_progression_of_rows s₂ X h₂ q X D r (C*(T₂*U)) F hq (le_refl X) hF hc₂ rows₂
  have e := two_cutoff_distance_of_comparisons y q D A B P e₁ e₂ small large hP hB side₁ side₂ center
  have htwo : Γ ⊢[PRAAx] le two X := by ipra_le! using [X]
  have mesh := comparator_harmonic_geometry two X D Common.one_le_two htwo hD
  have half : Γ ⊢[PRAAx] le F (two*U) := (harmonic_dyadic_unit_bounds mesh.andE₁ mesh.andE₂).andE₁
  have hK : Γ ⊢[PRAAx] le (two*(K*succ (blog X))) R := relative_orthogonality_payment y hy
  have orth : Γ ⊢[PRAAx] le (K*w*F) (R*(C*U)) := by ipra_le! with [half, hK] using [K, w, F, R, C, U, X]
  have oPay : Γ ⊢[PRAAx] le ((K*w*F)*B*F) ((P*B)*(C*U)) :=
    by ipra_le! with [orth] using [K, w, F, R, C, U, P, X, L]
  have aPay : Γ ⊢[PRAAx] le (A*P*F) ((P*B)*(C*(T₀*U))) :=
    by ipra_le! with [analytic] using [F, P, C, U, X, L]
  have outPay : Γ ⊢[PRAAx] le (((e₂+two*e₁)*B+A*P)*F) ((P*B)*(C*(T*U))) :=
    by ipra_le! with [oPay, aPay, allowance] using [e₁, e₂, K, w, F, R, C, U, P, X, L]
  exact scaled_radius_gap (harmonicWeight M F X q) (two*harmonicWeight M F y q)
    C F _ (P*B) (T*U) (Common.one_le_succ _) hF (by ipra_pos [hP, hB]) e outPay

/-- Two independent finite-row payments and the centered analytic payment
give the signed gap with one harmonic unit reserved for character orthogonality. -/
theorem harmonic_gap_of_relative_reserved_pair (s₁ s₂ y h₁ h₂ q D A B T₀ T₁ T₂ T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc₁ : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q (relativeOrthogonalityClock y))) (charClock s₁))
    (hc₂ : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q (relativeOrthogonalityClock y))) (charClock s₂))
    (center : let X := two*y
      let small := perronValue s₁ y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s₂ X h₂ q X D) (qadd small small) A B)
    (analytic : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T₀*U))))
    (rows₁ : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (rowNumerator s₁ y h₁ q X D*F) (rowDenominator s₁ X D*(succ (count q)*(T₁*U))))
    (rows₂ : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (rowNumerator s₂ X h₂ q X D*F) (rowDenominator s₂ X D*(succ (count q)*(T₂*U))))
    (allowance : Γ ⊢[PRAAx] le (T₀+two*T₁+T₂+one) T) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T := by
  let X := two*y
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let U := harmonicUnit X D
  let C := succ (count q)
  have hyX : Γ ⊢[PRAAx] le y X := by ipra_le! using [X]
  have hX : Γ ⊢[PRAAx] le one X := by ipra_pos using [X]
  have hF := factorial_positive (Γ := Γ) L
  have hE₁ := row_denominator_positive s₁ X D hX hD
  have hE₂ := row_denominator_positive s₂ X D hX hD
  exact harmonic_gap_of_relative_reserved_pair_of_paid_rows s₁ s₂ y h₁ h₂ q D A B T₀ T₁ T₂ T
    hq hy hD hB hc₁ hc₂ center analytic
    (distance_radius_mono _ _ _ _ _ _ hE₁ hF (le_congr (.eqRefl _) (mul_comm _ _) rows₁)
      (average_sum_against_character_first s₁ y h₁ q X D hq hh₁ hX hD hyX))
    (distance_radius_mono _ _ _ _ _ _ hE₂ hF (le_congr (.eqRefl _) (mul_comm _ _) rows₂)
      (average_sum_against_character_first s₂ X h₂ q X D hq hh₂ hX hD (le_refl X))) allowance

/-- At the original report widths and independent report observations,
only the centered analytic estimate and the two finite-row payments remain. -/
theorem harmonic_gap_of_report_relative_reserved_pair (v₁ v₂ y q H₁ H₂ D A B T₀ T₁ T₂ T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hqy : Γ ⊢[PRAAx] le q y) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hH₁ : Γ ⊢[PRAAx] le one H₁) (hH₂ : Γ ⊢[PRAAx] le one H₂)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (center : let X := two*y
      let s₁ := nonprincipalReportObservation v₁ q y H₁
      let s₂ := nonprincipalReportObservation v₂ q X H₂
      let small := perronValue s₁ y (reportHT y) q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s₂ X (reportHT X) q X D) (qadd small small) A B)
    (analytic : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T₀*U))))
    (rows₁ : let X := two*y
      let s := nonprincipalReportObservation v₁ q y H₁
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le ((count q*rowBudget s y (reportHT y) X D)*F)
        ((num 64*rowErrorDenominator (clock s) X D)*(succ (count q)*(T₁*U))))
    (rows₂ : let X := two*y
      let s := nonprincipalReportObservation v₂ q X H₂
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le ((count q*rowBudget s X (reportHT X) X D)*F)
        ((num 64*rowErrorDenominator (clock s) X D)*(succ (count q)*(T₂*U))))
    (allowance : Γ ⊢[PRAAx] le (T₀+two*T₁+T₂+one) T) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T := by
  let X := two*y
  let s₁ := nonprincipalReportObservation v₁ q y H₁
  let s₂ := nonprincipalReportObservation v₂ q X H₂
  have hy₁ : Γ ⊢[PRAAx] le one y := by ipra_le!
  ipra_rcases report_relative_column_clocks v₁ v₂ q y H₁ H₂ hq hqy hy₁ hH₁ hH₂ as ⟨c₁, c₂⟩
  exact harmonic_gap_of_relative_reserved_pair s₁ s₂ y (reportHT y) (reportHT X) q D A B T₀ T₁ T₂ T
    hq hy₁ (report_smoothing_guards y hy).andE₁ (report_smoothing_guards X (by ipra_le! using [X])).andE₁
    hD hB c₁ c₂ center analytic rows₁ rows₂ allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronRelativeComparison
