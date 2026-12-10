import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardAggregate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronReportEndpoint

/-!
# The harmonic progression gap from the two principal average bounds

`RetainedCharacterPerronReportEndpoint.harmonic_gap_of_accepted_retained_reports` derives the signed
harmonic comparator gap `harmonicProgressionGap D N q (45500 · reportScale N)` of a modulus `q` from
the accepted retained ordinals at the cutoffs `N` and `2N` and from the two left certificate bits
`leftCertificateBit q N N = 1`, `leftCertificateBit q N (2N) = 1`. Each bit is used once, to bound
the principal sample of its report about the pole centre. This module proves the same statements
from the two bounds `RHRootGuardAverage.principalAverageBound N N q` and
`principalAverageBound N (2N) q`:

* `retained_report_pair_of_bounds`
  (`RetainedCharacterPerronTwoCutoff.certified_literal_retained_report_pair`);
* `harmonic_gap_with_payments_of_bounds`
  (`harmonic_gap_of_accepted_retained_reports_with_payments`);
* `harmonic_gap_of_bounds` (`harmonic_gap_of_accepted_retained_reports`).

Not proved: the two principal average bounds (hypotheses `hprin₁`, `hprin₂`) and the accepted
retained ordinals at the two cutoffs (hypotheses `hord₁`, `hord₂`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardGap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComparatorHarmonicProgressions (harmonicUnit)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qadd positive_product)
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
open RetainedCharacterPerronTwoCutoff (perronValue literalRetainedReportPairRadius literalRetainedReportRadius)
open RetainedCharacterPerronTwoCutoffBudget (report_relative_column_clocks)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator row_error_denominator_positive)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedPrimePowerEulerName (clock charClock)
open RetainedPrincipalFiniteEulerSchedule (sampleClock)
open RetainedPrincipalReportRowPayment (principal_report_retained_payment)
open RetainedPrincipalPoleCenter (center)
open RetainedPrincipalPoleTwoCutoff (actual_report_values_at_double)
open RHRootGuardAverage (principalAverageBound)
open RHRootGuardAggregate (literal_average_retained_of_bound)

open private paid_retained_rows from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronReportEndpoint

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal Perron values of the two reports are close to doubling at the shared factorial
mesh, with the principal logarithm error charged only at retained prime powers; from the two
principal average bounds. -/
theorem retained_report_pair_of_bounds (v₁ v₂ N q D : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q N) (hD : Γ ⊢[PRAAx] le one D)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hprin₁ : Γ ⊢[PRAAx] principalAverageBound N N q)
    (hprin₂ : Γ ⊢[PRAAx] principalAverageBound N (two*N) q)
    (hord₁ : Γ ⊢[PRAAx] reportOrdinalsAccepted N N q)
    (hord₂ : Γ ⊢[PRAAx] reportOrdinalsAccepted N (two*N) q) :
    let X := two*N
    let s₁ := nonprincipalReportObservation v₁ q N (succ (reportJT q N))
    let s₂ := nonprincipalReportObservation v₂ q X (succ (reportJT q X))
    let low := perronValue s₁ N (reportHT N) q X D
    let high := perronValue s₂ X (reportHT X) q X D
    let R := literalRetainedReportPairRadius N q D
    Γ ⊢[PRAAx] le one R.2 ⋏ distanceBounded high (qadd low low) R.1 R.2 := by
  intro X s₁ s₂ low high R
  let B₁ := literalRetainedReportRadius N N q D
  let B₂ := literalRetainedReportRadius N X q D
  have hNX : Γ ⊢[PRAAx] le N X :=
    le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N Common.one_le_two)
  have hX : Γ ⊢[PRAAx] le one X := le_trans (le_trans (Common.one_le_succ (num 99)) hN) hNX
  have hB₁ : Γ ⊢[PRAAx] le one B₁.2 := row_error_denominator_positive
    (sampleClock q (reportJT q N) (reportLT N)) X D hX hD
  have hB₂ : Γ ⊢[PRAAx] le one B₂.2 := row_error_denominator_positive
    (sampleClock q (reportJT q X) (reportLT N)) X D hX hD
  have e₁ : Γ ⊢[PRAAx] distanceBounded low (center N (reportHT N)) B₁.1 B₁.2 :=
    literal_average_retained_of_bound v₁ N N q (succ (reportJT q N)) X D
      hN (le_refl N) hNX hq hqN hv₁ (le_refl _) (le_of_eq_add (d := num 7) (by ipra_ring))
      hprin₁ hord₁ hX hD hNX
  have e₂ : Γ ⊢[PRAAx] distanceBounded high (center X (reportHT X)) B₂.1 B₂.2 :=
    literal_average_retained_of_bound v₂ N X q (succ (reportJT q X)) X D
      hN hNX (le_refl X) hq hqN hv₂ (le_refl _) (le_of_eq_add (d := num 7) (by ipra_ring))
      hprin₂ hord₂ hX hD (le_refl X)
  exact .andI (positive_product _ _ (positive_product _ _ Common.one_le_two hB₂) hB₁)
    (actual_report_values_at_double low high N B₁.1 B₁.2 B₂.1 B₂.2 hN hB₁ hB₂ e₁ e₂)

/-- The two principal average bounds and four retained-row payments give
the signed gap at the original harmonic comparator allowance. -/
theorem harmonic_gap_with_payments_of_bounds (v₁ v₂ N q D P₁ P₂ W₁ W₂ : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q N) (hD : Γ ⊢[PRAAx] le one D)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hprin₁ : Γ ⊢[PRAAx] principalAverageBound N N q)
    (hprin₂ : Γ ⊢[PRAAx] principalAverageBound N (two*N) q)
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
  have pair := retained_report_pair_of_bounds v₁ v₂ N q D hN hq hqN hD hv₁ hv₂ hprin₁ hprin₂ hord₁ hord₂
  have analytic := report_pair_analytic_payment_of_principal N q D P₁ P₂
    (principalRetainedRowError p₁ N h₁ X D) (principalRetainedRowError p₂ X h₂ X D) hN hD principal₁ principal₂
  have r₁ := paid_retained_rows s₁ N h₁ q X D W₁ hq (report_smoothing_guards N hN).andE₁ hX hD hNX rows₁
  have r₂ := paid_retained_rows s₂ X h₂ q X D W₂ hq (report_smoothing_guards X (le_trans hN hNX)).andE₁
    hX hD (le_refl X) rows₂
  exact harmonic_gap_of_relative_reserved_pair_of_paid_rows s₁ s₂ N h₁ h₂ q D R.1 R.2 T₀ W₁ W₂
    (num 45500*reportScale N) hq hn hD pair.andE₁ c.andE₁ c.andE₂ pair.andE₂ analytic r₁ r₂
    (literal_report_reserves_fit N P₁ P₂ W₁ W₂ reserved)

/-- The two principal average bounds imply the harmonic progression gap at
the literal comparator allowance. The precision pays both retained cutoffs. -/
theorem harmonic_gap_of_bounds (v₁ v₂ N q D : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q N) (hD : Γ ⊢[PRAAx] le one D)
    (hcounts₁ : Γ ⊢[PRAAx] le (retainedCount N) D)
    (hcounts₂ : Γ ⊢[PRAAx] le (retainedCount (two*N)) D)
    (hv₁ : Γ ⊢[PRAAx] le v₁ (majorantBits q (reportJT q N)))
    (hv₂ : Γ ⊢[PRAAx] le v₂ (majorantBits q (reportJT q (two*N))))
    (hprin₁ : Γ ⊢[PRAAx] principalAverageBound N N q)
    (hprin₂ : Γ ⊢[PRAAx] principalAverageBound N (two*N) q)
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
  exact harmonic_gap_with_payments_of_bounds v₁ v₂ N q D P₁ P₂ W W
    hN hq hqN hD hv₁ hv₂ hprin₁ hprin₂ hord₁ hord₂ low high rows₁ rows₂ (report_row_reserves_fit N hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardGap
