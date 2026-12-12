import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedScheduledOccurrenceContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms

/-! The scheduled rectangle's exact kernel clock pays the original left
sampling threshold at either of the two report cutoffs. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportSamplerClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open OneSidedReportScaleTerms (reportLT)
open RawCharacterRealWeightAgreement (rawClock)
open RetainedKernelNumeratorPolynomial (degreeCount phaseClock requiredClock)
open RetainedScheduledOccurrenceContour (sampleClock sampleClockAt scaleFactor scale_factor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem report_cutoff_length_fits (n₀ y h : PTm n)
    (hny : Γ ⊢[PRAAx] le n₀ y) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le (reportLT n₀) (succ (binaryLength (y+h))) := by
  let w := two+monus (two*n₀) one
  let B := binaryLength (y+h)
  have hw : Γ ⊢[PRAAx] le w (two*(y+h)) := by
    ipra_le! with [hny, hh, GaussianRationalMonicReconstruction.monus_le_left (two*n₀) one] using [w]
  have pow : Γ ⊢[PRAAx] le w (pw two (succ B)) := by
    ipra_le! with [hw, (binary_length_correct (y+h)).andE₁, pw_succ two B]
      using [GaussianCoefficientNameBounds.unit]
  ipra_rcases lt_or_le (succ B) (reportLT n₀) as low | hle with [pow]
  · exact .botE _ ((binary_length_minimal w (succ B) low).impE pow)
  · exact hle

private theorem threshold_le_twelve_bits (n₀ y h : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 3) y) (hny : Γ ⊢[PRAAx] le n₀ y) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) (num 12*binaryLength (y+h)) := by
  let B := binaryLength (y+h)
  have hB : Γ ⊢[PRAAx] le two B := by
    ipra_rcases lt_or_le one B as hlt | hle with [hy]
    · exact hlt
    · let Δ := le B one :: Γ
      have high : Δ ⊢[PRAAx] le (y+h) two := by
        ipra_le! with [(binary_length_correct (y+h)).andE₁, pw_le_pw_exp Common.one_le_two hle, pw_one two] using [B]
      exact .botE _ (le_lt_absurd _ (show Δ ⊢[PRAAx] le (num 3) two by ipra_le! with [hy, high]) (le_refl (num 3)))
  ipra_le! with [report_cutoff_length_fits n₀ y h hny hh, hB]

/-- The actual scheduled contour sampler already pays the left kernel
clock at either original cutoff, whenever the earlier cutoff is at most
the current one. No extra sampler refinement is needed. -/
theorem report_left_clock_le_sample_clock (C p n₀ y h H J V R S : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 3) y) (hny : Γ ⊢[PRAAx] le n₀ y) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le one H) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) (sampleClock C p (binaryLength (y+h)) H J y h V R S) := by
  have h1 := threshold_le_twelve_bits n₀ y h hy hny hh
  have hF := scale_factor_positive (Γ := Γ) C p (binaryLength (y+h)) H J y h V R
  dsimp only [scaleFactor] at hF
  dsimp only [sampleClock, sampleClockAt, requiredClock, rawClock, GaussianFastValueCut.exponent,
    RawCharacterRealWeightAgreement.comparisonBit, phaseClock,
    RawCharacterCommonTaylorRow.observationClockAtRadius, degreeCount]
  ipra_le! with [h1, hH, hS, hF]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportSamplerClock
