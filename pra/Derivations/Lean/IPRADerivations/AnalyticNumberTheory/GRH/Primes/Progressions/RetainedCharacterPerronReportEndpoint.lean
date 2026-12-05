import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAnalyticPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronRelativeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronReportRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedPrincipalReportRowPayment

/-! Recover the signed harmonic comparator gap from both accepted literal
reports and the retained finite-row payments. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComparatorHarmonicProgressions (harmonicUnit)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GammaEulerMesh (factorial_positive)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrimePowerCutoffTable (retainedCount)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RetainedCharacterHarmonicFubini (characterFirst)
open RetainedCharacterPerronAggregate (retainedRowBudget principalRetainedRowError reportOrdinalsAccepted
  nonprincipalReportObservation average_sum_against_character_first_retained)
open RetainedCharacterPerronAnalyticPayment (reportScale report_pair_analytic_payment_of_principal
  literal_report_reserves_fit report_row_reserves_fit)
open RetainedCharacterPerronRelativeComparison (harmonic_gap_of_relative_reserved_pair_of_paid_rows)
open RetainedCharacterPerronReportRows (report_retained_row_payment)
open RetainedCharacterPerronTwoCutoff (perronValue literalRetainedReportPairRadius certified_literal_retained_report_pair)
open RetainedCharacterPerronTwoCutoffBudget (report_relative_column_clocks)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator row_error_denominator_positive)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedPrimePowerEulerName (clock charClock)
open RetainedPrincipalFiniteEulerSchedule (sampleClock)
open RetainedPrincipalReportRowPayment (principal_report_retained_payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem paid_retained_rows (s y h q X D W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hyX : Γ ⊢[PRAAx] le y X)
    (paid : let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le ((count q*retainedRowBudget s y h X D)*F)
        ((num 64*rowErrorDenominator (clock s) X D)*(succ (count q)*(W*U)))) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (perronValue s y h q X D) (characterFirst q (charClock s) y M L)
      (succ (count q)*(W*harmonicUnit X D)) (fact L) := by
  have pos := positive_product _ _ (Common.one_le_succ (num 63))
    (row_error_denominator_positive (clock s) X D hX hD)
  exact distance_radius_mono _ _ _ _ _ _ pos (factorial_positive _) (le_congr (.eqRefl _) (mul_comm _ _) paid)
    (average_sum_against_character_first_retained s y h q X D hq hh hX hD hyX)

/-- The original accepted report grids and four retained-row payments give
the signed gap at the original harmonic comparator allowance. -/
theorem harmonic_gap_of_accepted_retained_reports_with_payments (v₁ v₂ N q D P₁ P₂ W₁ W₂ : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q N) (hD : Γ ⊢[PRAAx] le one D)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hleft₁ : Γ ⊢[PRAAx] leftCertificateBit q N N ≐ one)
    (hleft₂ : Γ ⊢[PRAAx] leftCertificateBit q N (two*N) ≐ one)
    (hord₁ : Γ ⊢[PRAAx] reportOrdinalsAccepted N N q)
    (hord₂ : Γ ⊢[PRAAx] reportOrdinalsAccepted N (two*N) q)
    (principal₁ : let X := two*N
      let p := sampleClock q (reportJT q N) (reportLT N)
      Γ ⊢[PRAAx] le (principalRetainedRowError p N (reportHT N) X D) (rowErrorDenominator p X D*P₁))
    (principal₂ : let X := two*N
      let p := sampleClock q (reportJT q X) (reportLT N)
      Γ ⊢[PRAAx] le (principalRetainedRowError p X (reportHT X) X D) (rowErrorDenominator p X D*P₂))
    (rows₁ : let X := two*N
      let s := nonprincipalReportObservation v₁ q N (succ (reportJT q N))
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le ((count q*retainedRowBudget s N (reportHT N) X D)*F)
        ((num 64*rowErrorDenominator (clock s) X D)*(succ (count q)*(W₁*U))))
    (rows₂ : let X := two*N
      let s := nonprincipalReportObservation v₂ q X (succ (reportJT q X))
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le ((count q*retainedRowBudget s X (reportHT X) X D)*F)
        ((num 64*rowErrorDenominator (clock s) X D)*(succ (count q)*(W₂*U))))
    (reserved : Γ ⊢[PRAAx] le (num 4*P₁+two*P₂+two*W₁+W₂+one) (num 6033*reportScale N)) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D N q (num 45500*reportScale N) := by
  let X := two*N
  let H₁ := succ (reportJT q N)
  let H₂ := succ (reportJT q X)
  let s₁ := nonprincipalReportObservation v₁ q N H₁
  let s₂ := nonprincipalReportObservation v₂ q X H₂
  let h₁ := reportHT N
  let h₂ := reportHT X
  let L := reportLT N
  let p₁ := sampleClock q (reportJT q N) L
  let p₂ := sampleClock q (reportJT q X) L
  let R := literalRetainedReportPairRadius N q D
  let T₀ := num 39467*reportScale N+num 4*P₁+two*P₂
  have hn := le_trans (Common.one_le_succ (num 99)) hN
  have hNX : Γ ⊢[PRAAx] le N X :=
    le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N Common.one_le_two)
  have hX := le_trans hn hNX
  have c := report_relative_column_clocks v₁ v₂ q N H₁ H₂ hq hqN hn (Common.one_le_succ _) (Common.one_le_succ _)
  have pair := certified_literal_retained_report_pair v₁ v₂ N q D hN hq hqN hD hv₁ hv₂ hleft₁ hleft₂ hord₁ hord₂
  have analytic := report_pair_analytic_payment_of_principal N q D P₁ P₂
    (principalRetainedRowError p₁ N h₁ X D) (principalRetainedRowError p₂ X h₂ X D) hN hD principal₁ principal₂
  have r₁ := paid_retained_rows s₁ N h₁ q X D W₁ hq (report_smoothing_guards N hN).andE₁ hX hD hNX rows₁
  have r₂ := paid_retained_rows s₂ X h₂ q X D W₂ hq (report_smoothing_guards X (le_trans hN hNX)).andE₁
    hX hD (le_refl X) rows₂
  exact harmonic_gap_of_relative_reserved_pair_of_paid_rows s₁ s₂ N h₁ h₂ q D R.1 R.2 T₀ W₁ W₂
    (num 45500*reportScale N) hq hn hD pair.andE₁ c.andE₁ c.andE₂ pair.andE₂ analytic r₁ r₂
    (literal_report_reserves_fit N P₁ P₂ W₁ W₂ reserved)

/-- The accepted original grids imply the harmonic progression gap at
the literal comparator allowance. The precision pays both retained cutoffs. -/
theorem harmonic_gap_of_accepted_retained_reports (v₁ v₂ N q D : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q N) (hD : Γ ⊢[PRAAx] le one D)
    (hcounts₁ : Γ ⊢[PRAAx] le (retainedCount N) D)
    (hcounts₂ : Γ ⊢[PRAAx] le (retainedCount (two*N)) D)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hleft₁ : Γ ⊢[PRAAx] leftCertificateBit q N N ≐ one)
    (hleft₂ : Γ ⊢[PRAAx] leftCertificateBit q N (two*N) ≐ one)
    (hord₁ : Γ ⊢[PRAAx] reportOrdinalsAccepted N N q)
    (hord₂ : Γ ⊢[PRAAx] reportOrdinalsAccepted N (two*N) q) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D N q (num 45500*reportScale N) := by
  let X := two*N
  let H₁ := succ (reportJT q N)
  let H₂ := succ (reportJT q X)
  let L := reportLT N
  let P₁ := two*(succ (isqrt N)*(L*L))+num 3
  let P₂ := two*(succ (isqrt X)*(L*L))+num 3
  let W := num 18*reportScale N
  have hn := le_trans (Common.one_le_succ (num 99)) hN
  have hNX : Γ ⊢[PRAAx] le N X :=
    le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N Common.one_le_two)
  have hX := le_trans hN hNX
  have hx₂ : Γ ⊢[PRAAx] le two X :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two hn)
  have low := principal_report_retained_payment N q N X D hN hNX hq hcounts₁
  have high := principal_report_retained_payment N q X X D hX (le_refl X) hq hcounts₂
  have rows₁ := report_retained_row_payment N v₁ q N H₁ X D hN hNX hn (Common.one_le_succ _) hx₂ hD hcounts₁
  have rows₂ := report_retained_row_payment N v₂ q X H₂ X D hX (le_refl X) hn (Common.one_le_succ _) hx₂ hD hcounts₂
  exact harmonic_gap_of_accepted_retained_reports_with_payments v₁ v₂ N q D P₁ P₂ W W
    hN hq hqN hD hv₁ hv₂ hleft₁ hleft₂ hord₁ hord₂ low high rows₁ rows₂ (report_row_reserves_fit N hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportEndpoint
