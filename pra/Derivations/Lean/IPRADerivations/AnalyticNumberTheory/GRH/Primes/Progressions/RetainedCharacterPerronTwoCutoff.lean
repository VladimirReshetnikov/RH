import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalPoleTwoCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAggregate
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianRadiusIntegerGap

/-! Combine the actual Perron aggregates at the two comparator cutoffs
and clear their shared harmonic denominator into the signed integer gap. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RetainedPrincipalFiniteEulerSchedule (sampleClock)
open RetainedPrincipalPoleCenter (center)
open RetainedPrincipalPoleTwoCutoff (actual_report_values_at_double)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_scale distance_triangle_same)
open GaussianNameArithmetic (sum_distance)
open GammaEulerMesh (factorial_positive)
open GeneratedExponentTables (count)
open PrimePowerCutoffTable (retainedCount)
open ComparatorHarmonicProgressions (harmonicWeight harmonicUnit)
open RetainedCharacterPerronAggregate (nonprincipalAverageSum principalRow rowBudget average_sum_against_progression
  nonprincipalReportObservation principalRowError principalRetainedRowError reportOrdinalsAccepted
  certified_report_literal_average certified_report_literal_average_retained)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator row_error_denominator_positive)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedPrimePowerEulerName (clock charClock)
open GaussianRadiusIntegerGap (scaled_radius_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal one-cutoff aggregate used by the signed comparison. -/
def perronValue (s y h q X D : PTm n) : PTm n :=
  qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D)

/-- The common error denominator of the actual two Perron aggregates,
before adding a centered analytic error. -/
def aggregateDenominator (s X D r : PTm n) : PTm n := (num 64*rowErrorDenominator (clock s) X D)*pw two r

/-- Preserve both actual finite error contributions at the supplied cutoff. -/
def aggregateError (s y h q X D r : PTm n) : PTm n :=
  (count q*rowBudget s y h X D)*pw two r+
    (retainedCount y*harmonicDyadicHorizon X D)*(num 64*rowErrorDenominator (clock s) X D)

/-- The error of the original two-cutoff comparison after including the
centered bound with numerator A and denominator B. -/
def twoCutoffError (s y h₁ h₂ q D r A B : PTm n) : PTm n :=
  let X := two*y
  let e₁ := aggregateError s y h₁ q X D r
  let e₂ := aggregateError s X h₂ q X D r
  (e₂+two*e₁)*B+A*aggregateDenominator s X D r

private theorem cutoff_range (y : PTm n) : Γ ⊢[PRAAx] le y (two*y) :=
  le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y Common.one_le_two)

private theorem aggregate_pos (s X D r : PTm n) (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (aggregateDenominator s X D r) :=
  positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 63))
    (row_error_denominator_positive (clock s) X D hX hD)) (unit_positive r)

/-- Combine two comparator approximations at their common error denominator
with a centered estimate of the two original samples. -/
theorem two_cutoff_distance_of_comparisons (y q D A B P E₁ E₂ small large : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hB : Γ ⊢[PRAAx] le one B)
    (h₁ : let X := two*y
      let M := harmonicDyadicMesh X D
      let F := fact (harmonicDyadicHorizon X D)
      Γ ⊢[PRAAx] distanceBounded small (radiusPoint (succ (count q)*harmonicWeight M F y q) F) E₁ P)
    (h₂ : let X := two*y
      let M := harmonicDyadicMesh X D
      let F := fact (harmonicDyadicHorizon X D)
      Γ ⊢[PRAAx] distanceBounded large (radiusPoint (succ (count q)*harmonicWeight M F X q) F) E₂ P)
    (center : Γ ⊢[PRAAx] distanceBounded large (qadd small small) A B) :
    let X := two*y
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let C := succ (count q)
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*harmonicWeight M F X q) F)
      (radiusPoint (C*(two*harmonicWeight M F y q)) F)
      ((E₂+two*E₁)*B+A*P) (P*B) := by
  let X := two*y
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let C := succ (count q)
  let U := harmonicWeight M F y q
  let V := harmonicWeight M F X q
  let u := radiusPoint (C*U) F
  let v := radiusPoint (C*V) F
  have hPB := positive_product _ _ hP hB
  have up : Γ ⊢[PRAAx] distanceBounded v large (E₂*B) (P*B) :=
    distance_radius_scale hP hB (distance_symmetric _ _ _ _ hP h₂)
  have mid : Γ ⊢[PRAAx] distanceBounded large (qadd small small) (A*P) (P*B) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm B P) (distance_radius_scale hB hP center)
  have down : Γ ⊢[PRAAx] distanceBounded (qadd small small) (qadd u u) ((E₁+E₁)*B) (P*B) :=
    distance_radius_scale hP hB (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hP h₁ h₁)
  have total := distance_triangle_same _ _ _ _ _ _ hPB (distance_triangle_same _ _ _ _ _ _ hPB up mid) down
  have double : Γ ⊢[PRAAx] qadd u u ≐ radiusPoint (C*(two*U)) F :=
    (radius_add_same (C*U) (C*U) F (factorial_positive L)).eqTrans (radius_congr (by ipra_ring) (.eqRefl F))
  have error : Γ ⊢[PRAAx] E₂*B+A*P+(E₁+E₁)*B ≐ (E₂+two*E₁)*B+A*P := by ipra_ring
  exact distance_congr (.eqRefl v) double error (.eqRefl _) total

/-- At the exact common comparator mesh, pay the two finite cutoff errors
and a centered analytic bound on their actual Perron aggregates. -/
theorem two_cutoff_distance (s y h₁ h₂ q D r A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s))
    (center : let X := two*y
      let small := perronValue s y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s X h₂ q X D) (qadd small small) A B) :
    let X := two*y
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let C := succ (count q)
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*harmonicWeight M F X q) F)
      (radiusPoint (C*(two*harmonicWeight M F y q)) F)
      (twoCutoffError s y h₁ h₂ q D r A B) (aggregateDenominator s X D r*B) := by
  let X := two*y
  let P := aggregateDenominator s X D r
  let small := perronValue s y h₁ q X D
  let large := perronValue s X h₂ q X D
  let E₁ := aggregateError s y h₁ q X D r
  let E₂ := aggregateError s X h₂ q X D r
  have hyX : Γ ⊢[PRAAx] le y X := cutoff_range y
  have hX := le_trans hy hyX
  have hP := aggregate_pos s X D r hX hD
  have h₁ := average_sum_against_progression s y h₁ q X D r hq hh₁ hy hyX hD hc
  have h₂ := average_sum_against_progression s X h₂ q X D r hq hh₂ hX (le_refl X) hD hc
  exact two_cutoff_distance_of_comparisons y q D A B P E₁ E₂ small large hP hB h₁ h₂ center

/-- Pay the exact comparator allowance using one centered analytic
bound on the literal Perron pair and the two verified aggregate errors. -/
theorem harmonic_gap_of_centered_pair (s y h₁ h₂ q D r A B T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s))
    (center : let X := two*y
      let small := perronValue s y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s X h₂ q X D) (qadd small small) A B)
    (pay : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let C := succ (count q)
      Γ ⊢[PRAAx] le (twoCutoffError s y h₁ h₂ q D r A B*F)
        ((aggregateDenominator s X D r*B)*(C*(T*harmonicUnit X D)))) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T := by
  let X := two*y
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let C := succ (count q)
  let P := aggregateDenominator s X D r
  have hP := aggregate_pos s X D r (le_trans hy (cutoff_range y)) hD
  exact scaled_radius_gap (harmonicWeight M F X q) (two*harmonicWeight M F y q)
    C F (twoCutoffError s y h₁ h₂ q D r A B) (P*B) (T*harmonicUnit X D)
    (Common.one_le_succ _) (factorial_positive L) (positive_product P B hP hB)
    (two_cutoff_distance s y h₁ h₂ q D r A B hq hy hh₁ hh₂ hD hB hc center) pay

/-- Clear the two finite error denominators when the cutoffs use separate observations. -/
def twoCutoffErrorAtObservations (s₁ s₂ y h₁ h₂ q D r A B : PTm n) : PTm n :=
  let X := two*y
  let P₁ := aggregateDenominator s₁ X D r
  let P₂ := aggregateDenominator s₂ X D r
  let e₁ := aggregateError s₁ y h₁ q X D r
  let e₂ := aggregateError s₂ X h₂ q X D r
  (e₂*P₁+two*(e₁*P₂))*B+A*(P₁*P₂)

def twoCutoffDenominatorAtObservations (s₁ s₂ y D r B : PTm n) : PTm n :=
  let X := two*y
  (aggregateDenominator s₁ X D r*aggregateDenominator s₂ X D r)*B

/-- The two literal comparator cutoffs use the same factorial scale, even when
their Perron samples use independently scheduled observations. -/
theorem two_cutoff_distance_at_observations (s₁ s₂ y h₁ h₂ q D r A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc₁ : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s₁))
    (hc₂ : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s₂))
    (center : let X := two*y
      let small := perronValue s₁ y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s₂ X h₂ q X D) (qadd small small) A B) :
    let X := two*y
    let M := harmonicDyadicMesh X D
    let F := fact (harmonicDyadicHorizon X D)
    let C := succ (count q)
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (C*harmonicWeight M F X q) F)
      (radiusPoint (C*(two*harmonicWeight M F y q)) F)
      (twoCutoffErrorAtObservations s₁ s₂ y h₁ h₂ q D r A B)
      (twoCutoffDenominatorAtObservations s₁ s₂ y D r B) := by
  let X := two*y
  let P₁ := aggregateDenominator s₁ X D r
  let P₂ := aggregateDenominator s₂ X D r
  let small := perronValue s₁ y h₁ q X D
  let large := perronValue s₂ X h₂ q X D
  let E₁ := aggregateError s₁ y h₁ q X D r
  let E₂ := aggregateError s₂ X h₂ q X D r
  have hyX : Γ ⊢[PRAAx] le y X := cutoff_range y
  have hX := le_trans hy hyX
  have hp₁ := aggregate_pos s₁ X D r hX hD
  have hp₂ := aggregate_pos s₂ X D r hX hD
  have h₁ := average_sum_against_progression s₁ y h₁ q X D r hq hh₁ hy hyX hD hc₁
  have h₂ := average_sum_against_progression s₂ X h₂ q X D r hq hh₂ hX (le_refl X) hD hc₂
  have upper := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm P₂ P₁)
    (distance_radius_scale hp₂ hp₁ h₂)
  exact two_cutoff_distance_of_comparisons y q D A B (P₁*P₂) (E₁*P₂) (E₂*P₁) small large
    (positive_product _ _ hp₁ hp₂) hB (distance_radius_scale hp₁ hp₂ h₁) upper center

/-- An explicit allowance for the two independent observations gives the
signed gap at the unchanged comparator mesh and harmonic unit. -/
theorem harmonic_gap_of_centered_pair_at_observations (s₁ s₂ y h₁ h₂ q D r A B T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc₁ : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s₁))
    (hc₂ : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s₂))
    (center : let X := two*y
      let small := perronValue s₁ y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s₂ X h₂ q X D) (qadd small small) A B)
    (pay : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let C := succ (count q)
      Γ ⊢[PRAAx] le (twoCutoffErrorAtObservations s₁ s₂ y h₁ h₂ q D r A B*F)
        (twoCutoffDenominatorAtObservations s₁ s₂ y D r B*(C*(T*harmonicUnit X D)))) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T := by
  let X := two*y
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let F := fact L
  let C := succ (count q)
  let P₁ := aggregateDenominator s₁ X D r
  let P₂ := aggregateDenominator s₂ X D r
  have hX := le_trans hy (cutoff_range y)
  have hp₁ := aggregate_pos s₁ X D r hX hD
  have hp₂ := aggregate_pos s₂ X D r hX hD
  have pos : Γ ⊢[PRAAx] le one (twoCutoffDenominatorAtObservations s₁ s₂ y D r B) :=
    positive_product (P₁*P₂) B (positive_product P₁ P₂ hp₁ hp₂) hB
  exact scaled_radius_gap (harmonicWeight M F X q) (two*harmonicWeight M F y q)
    C F (twoCutoffErrorAtObservations s₁ s₂ y h₁ h₂ q D r A B)
    (twoCutoffDenominatorAtObservations s₁ s₂ y D r B) (T*harmonicUnit X D)
    (Common.one_le_succ _) (factorial_positive L) pos
    (two_cutoff_distance_at_observations s₁ s₂ y h₁ h₂ q D r A B hq hy hh₁ hh₂ hD hB hc₁ hc₂ center) pay

private def literalReportRadiusOf (principalError : PTm n → PTm n → PTm n → PTm n → PTm n → PTm n)
    (N y q D : PTm n) : PTm n × PTm n :=
  let h := reportHT y
  let L := reportLT N
  let p := sampleClock q (reportJT q y) L
  let X := two*N
  let E := rowErrorDenominator p X D
  let R := (num 5637*count q+num 5638)*(succ (isqrt y)*(L*L))
  (principalError p y h X D+R*E, E)

/-- The certified literal radius at either cutoff, with the common
factorial horizon fixed at twice the smaller cutoff. -/
def literalReportRadius (N y q D : PTm n) : PTm n × PTm n :=
  literalReportRadiusOf principalRowError N y q D

/-- The literal radius when only retained prime powers pay the row error. -/
def literalRetainedReportRadius (N y q D : PTm n) : PTm n × PTm n :=
  literalReportRadiusOf principalRetainedRowError N y q D

private def literalReportPairRadiusOf (N : PTm n) (low high : PTm n × PTm n) : PTm n × PTm n :=
  (low.2*(two*high.1+reportHT N*high.2)+num 4*low.1*high.2, two*high.2*low.2)

/-- The radius for the doubled-cutoff comparison, including the difference
between the two actual smoothing widths. -/
def literalReportPairRadius (N q D : PTm n) : PTm n × PTm n :=
  literalReportPairRadiusOf N (literalReportRadius N N q D) (literalReportRadius N (two*N) q D)

/-- The doubled-cutoff radius with the retained prime-power counts at both cutoffs. -/
def literalRetainedReportPairRadius (N q D : PTm n) : PTm n × PTm n :=
  literalReportPairRadiusOf N
    (literalRetainedReportRadius N N q D) (literalRetainedReportRadius N (two*N) q D)

private theorem literal_report_pair_of_reports (v₁ v₂ N q D : PTm n)
    (principalError : PTm n → PTm n → PTm n → PTm n → PTm n → PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hD : Γ ⊢[PRAAx] le one D)
    (endpoint : ∀ (v y : PTm n), (Γ ⊢[PRAAx] le N y) → (Γ ⊢[PRAAx] le y (two*N)) →
      (Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y))) →
      (Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one) → (Γ ⊢[PRAAx] reportOrdinalsAccepted N y q) →
      let s := nonprincipalReportObservation v q y (succ (reportJT q y))
      let R := literalReportRadiusOf principalError N y q D
      Γ ⊢[PRAAx] distanceBounded (perronValue s y (reportHT y) q (two*N) D)
        (center y (reportHT y)) R.1 R.2)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hleft₁ : Γ ⊢[PRAAx] leftCertificateBit q N N ≐ one)
    (hleft₂ : Γ ⊢[PRAAx] leftCertificateBit q N (two*N) ≐ one)
    (hord₁ : Γ ⊢[PRAAx] reportOrdinalsAccepted N N q)
    (hord₂ : Γ ⊢[PRAAx] reportOrdinalsAccepted N (two*N) q) :
    let X := two*N
    let s₁ := nonprincipalReportObservation v₁ q N (succ (reportJT q N))
    let s₂ := nonprincipalReportObservation v₂ q X (succ (reportJT q X))
    let low := perronValue s₁ N (reportHT N) q X D
    let high := perronValue s₂ X (reportHT X) q X D
    let R := literalReportPairRadiusOf N
      (literalReportRadiusOf principalError N N q D) (literalReportRadiusOf principalError N X q D)
    Γ ⊢[PRAAx] le one R.2 ⋏ distanceBounded high (qadd low low) R.1 R.2 := by
  intro X s₁ s₂ low high R
  let B₁ := literalReportRadiusOf principalError N N q D
  let B₂ := literalReportRadiusOf principalError N X q D
  have hNX : Γ ⊢[PRAAx] le N X := cutoff_range N
  have hX : Γ ⊢[PRAAx] le one X := le_trans (le_trans (Common.one_le_succ (num 99)) hN) hNX
  have hB₁ : Γ ⊢[PRAAx] le one B₁.2 := row_error_denominator_positive
    (sampleClock q (reportJT q N) (reportLT N)) X D hX hD
  have hB₂ : Γ ⊢[PRAAx] le one B₂.2 := row_error_denominator_positive
    (sampleClock q (reportJT q X) (reportLT N)) X D hX hD
  exact .andI (positive_product _ _ (positive_product _ _ Common.one_le_two hB₂) hB₁)
    (actual_report_values_at_double low high N B₁.1 B₁.2 B₂.1 B₂.2 hN hB₁ hB₂
      (endpoint v₁ N (le_refl N) hNX hv₁ hleft₁ hord₁)
      (endpoint v₂ X hNX (le_refl X) hv₂ hleft₂ hord₂))

/-- The literal Perron values from two accepted reports are close to
doubling at the shared factorial mesh. Each report uses its own observation
and the first allowed contour height. -/
theorem certified_literal_report_pair (v₁ v₂ N q D : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q N) (hD : Γ ⊢[PRAAx] le one D)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hleft₁ : Γ ⊢[PRAAx] leftCertificateBit q N N ≐ one)
    (hleft₂ : Γ ⊢[PRAAx] leftCertificateBit q N (two*N) ≐ one)
    (hord₁ : Γ ⊢[PRAAx] reportOrdinalsAccepted N N q)
    (hord₂ : Γ ⊢[PRAAx] reportOrdinalsAccepted N (two*N) q) :
    let X := two*N
    let s₁ := nonprincipalReportObservation v₁ q N (succ (reportJT q N))
    let s₂ := nonprincipalReportObservation v₂ q X (succ (reportJT q X))
    let low := perronValue s₁ N (reportHT N) q X D
    let high := perronValue s₂ X (reportHT X) q X D
    let R := literalReportPairRadius N q D
    Γ ⊢[PRAAx] le one R.2 ⋏ distanceBounded high (qadd low low) R.1 R.2 := by
  refine literal_report_pair_of_reports v₁ v₂ N q D principalRowError hN hD ?_
    hv₁ hv₂ hleft₁ hleft₂ hord₁ hord₂
  intro v y hy hyX hv hleft hord
  have hX : Γ ⊢[PRAAx] le one (two*N) :=
    le_trans (le_trans (Common.one_le_succ (num 99)) hN) (cutoff_range N)
  exact certified_report_literal_average v N y q (succ (reportJT q y)) (two*N) D
    hN hy hyX hq hqN hv (le_refl _) (le_of_eq_add (d := num 7) (by ipra_ring)) hleft hord hX hD hyX

/-- The same actual reports with the principal logarithm error charged
only at retained prime powers. -/
theorem certified_literal_retained_report_pair (v₁ v₂ N q D : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q N) (hD : Γ ⊢[PRAAx] le one D)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hleft₁ : Γ ⊢[PRAAx] leftCertificateBit q N N ≐ one)
    (hleft₂ : Γ ⊢[PRAAx] leftCertificateBit q N (two*N) ≐ one)
    (hord₁ : Γ ⊢[PRAAx] reportOrdinalsAccepted N N q)
    (hord₂ : Γ ⊢[PRAAx] reportOrdinalsAccepted N (two*N) q) :
    let X := two*N
    let s₁ := nonprincipalReportObservation v₁ q N (succ (reportJT q N))
    let s₂ := nonprincipalReportObservation v₂ q X (succ (reportJT q X))
    let low := perronValue s₁ N (reportHT N) q X D
    let high := perronValue s₂ X (reportHT X) q X D
    let R := literalRetainedReportPairRadius N q D
    Γ ⊢[PRAAx] le one R.2 ⋏ distanceBounded high (qadd low low) R.1 R.2 := by
  refine literal_report_pair_of_reports v₁ v₂ N q D principalRetainedRowError hN hD ?_
    hv₁ hv₂ hleft₁ hleft₂ hord₁ hord₂
  intro v y hy hyX hv hleft hord
  have hX : Γ ⊢[PRAAx] le one (two*N) :=
    le_trans (le_trans (Common.one_le_succ (num 99)) hN) (cutoff_range N)
  exact certified_report_literal_average_retained v N y q (succ (reportJT q y)) (two*N) D
    hN hy hyX hq hqN hv (le_refl _) (le_of_eq_add (d := num 7) (by ipra_ring)) hleft hord hX hD hyX

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoff
