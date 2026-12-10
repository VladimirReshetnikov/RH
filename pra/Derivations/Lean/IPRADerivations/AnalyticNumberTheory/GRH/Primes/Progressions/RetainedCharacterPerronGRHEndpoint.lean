import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalAllModuliRealReport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedStrictLeftReport
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalNearRealReport
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportCollarScan
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicSmallDivisors
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronReportEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRealBand
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRightStripScan

/-! Uniform literal report certification implies the closed object GRH judgment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronGRHEndpoint

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
open ComparatorDyadicWeights (comparatorWeightPrecision)
open ComparatorHarmonicSmallDivisors (grh_of_small_divisor_harmonic_gaps)
open CountedDiskPrincipalGridCertificate (leftCertificateBit)
open PrimePowerCutoffTable (retainedCount subst_retainedCount)
open RetainedCharacterPerronAggregate (reportOrdinalsAccepted)
open RetainedCharacterPerronAnalyticPayment (shifted_comparator_allowance)
open RetainedCharacterPerronReportEndpoint (harmonic_gap_of_accepted_retained_reports)

variable {Γ : List (Fm PTm 3)}

abbrev reportCutoff : PTm 3 := Syn.shift (cutoffTm (var 0 : PTm 2))
abbrev reportModulus : PTm 3 := Syn.shift (degreeTm (var 1 : PTm 2))
private abbrev reportPrecision : PTm 3 := Syn.shift comparatorWeightPrecision

/-- The receiver's existing precision pays at least one unit for every
retained row at either cutoff. -/
private theorem shifted_report_precision :
    let N := reportCutoff
    let D := reportPrecision
    Γ ⊢[PRAAx] le one D ⋏ (le (retainedCount N) D ⋏ le (retainedCount (two*N)) D) := by
  intro N D
  let K₁ := retainedCount N
  let K₂ := retainedCount (two*N)
  let m := reportModulus
  let S := K₁+K₂
  have eq : D = succ (two*m*S) := by
    simp only [D,comparatorWeightPrecision,S,m,K₁,K₂,N,
      Syn.shift,PTm.subst_succ,PTm.subst_mul,PTm.subst_add,PTm.subst_num,subst_retainedCount]
    rfl
  have hm : Γ ⊢[PRAAx] le one m :=
    (Order.shift_one_le (degree_one_le (Γ := []) (var 1))).weaken (by simp)
  have hmul : Γ ⊢[PRAAx] le one (two*m) := Common.one_le_two_mul m hm
  have hs : Γ ⊢[PRAAx] le S (two*m*S) :=
    le_congr (one_mul S) (.eqRefl _) (mul_le_mul_right S hmul)
  rw [eq]
  exact .andI (Common.one_le_succ _) (.andI
    (le_trans (le_add_right K₁ K₂) (le_trans hs (le_succ_self _)))
    (le_trans (le_add_left K₂ K₁) (le_trans hs (le_succ_self _))))

/-- A small divisor in the receiver's context is a valid modulus for the
two literal reports. -/
theorem shifted_report_modulus
    (hd : Γ ⊢[PRAAx] dvd (var 0) reportModulus)
    (hr : Γ ⊢[PRAAx] le (var 0) (isqrt reportCutoff)) :
    Γ ⊢[PRAAx] le (num 100) reportCutoff ⋏ (le one (var 0) ⋏ le (var 0) reportCutoff) := by
  have hm : Γ ⊢[PRAAx] le one reportModulus :=
    (Order.shift_one_le (degree_one_le (Γ := []) (var 1))).weaken (by simp)
  have lower : Γ ⊢[PRAAx] le (num 100) reportCutoff := by
    simpa only [reportCutoff,cutoffTm,Syn.shift,PTm.subst_add,PTm.subst_num,Syn.subst_var]
      using (le_add_left (Γ := Γ) (num 100) (var (Fin.succ (0 : Fin 2))))
  exact .andI lower (.andI (Common.one_le_of_pos (pos_of_dvd (Common.pos_of_one_le hm) hd))
    (le_trans hr (Isqrt.le_self reportCutoff)))

/-- The principal left clearance and every retained nonprincipal grid
are certified at both literal cutoffs. -/
def acceptedReports {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two*N) ≐ one) ⋏
    reportOrdinalsAccepted N N q ⋏ reportOrdinalsAccepted N (two*N) q

/-- It suffices to derive the four grid certificates uniformly on the
small divisor rows in the analytic range. -/
theorem grh_of_shifted_report_certificates
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ acceptedReports reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_small_divisor_harmonic_gaps
  refine .impI ?_
  have reports := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let D := Syn.shift comparatorWeightPrecision
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have accepted := (reports.allOpen.wk.wk.impE hd).impE hs
  have geometry := shifted_report_modulus hd hs
  have precision := shifted_report_precision (Γ := Δ)
  rw [shifted_comparator_allowance (var 0)]
  exact harmonic_gap_of_accepted_retained_reports zero zero N q D geometry.andE₁ geometry.andE₂.andE₁
    geometry.andE₂.andE₂ precision.andE₁ precision.andE₂.andE₁ precision.andE₂.andE₂
    (zero_le _) (zero_le _) accepted.andE₁ accepted.andE₂.andE₁ accepted.andE₂.andE₂.andE₁
    accepted.andE₂.andE₂.andE₂

/-- Uniform small-divisor report input formula at `reportCutoff`. -/
abbrev reportInputFormula (test : {n : ℕ} → PTm n → PTm n → Fm PTm n) : Fm PTm 2 :=
  (largeRange ⋏ sieveLargeRange) ⟶
    Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ test reportCutoff (var 0))

/-- Conjunction of principal (`P`) and retained (`R`) report tests at both cutoffs `N` and `2*N`. -/
abbrev twoCutoffInputs {n : ℕ}
    (P : {k : ℕ} → PTm k → PTm k → PTm k → Fm PTm k)
    (R : {k : ℕ} → PTm k → PTm k → PTm k → Fm PTm k)
    (N q : PTm n) : Fm PTm n :=
  (P q N N ⋏ P q N (two * N)) ⋏ R N N q ⋏ R N (two * N) q

private theorem transfer_report_inputs
    (old new : {k : ℕ} → PTm k → PTm k → Fm PTm k)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula new)
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
      (Θ ⊢[PRAAx] new N q) → (Θ ⊢[PRAAx] old N q)) :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula old := by
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have geometry := shifted_report_modulus hd hs
  exact reduce N q geometry.andE₂.andE₁ geometry.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)

private theorem grh_of_report_inputs
    (test : {n : ℕ} → PTm n → PTm n → Fm PTm n)
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
      (Θ ⊢[PRAAx] test N q) → (Θ ⊢[PRAAx] acceptedReports N q))
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula test) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_shifted_report_certificates (transfer_report_inputs (@acceptedReports) test h reduce)

private theorem grh_of_two_cutoff_pair
    (P : {k : ℕ} → PTm k → PTm k → PTm k → Fm PTm k)
    (R : {k : ℕ} → PTm k → PTm k → PTm k → Fm PTm k)
    (hP : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (q N : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
      (Θ ⊢[PRAAx] P q N N ⋏ P q N (two * N)) →
      (Θ ⊢[PRAAx] (leftCertificateBit q N N ≐ one) ⋏ (leftCertificateBit q N (two * N) ≐ one)))
    (hR : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N M q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] R N M q) →
      (Θ ⊢[PRAAx] reportOrdinalsAccepted N M q))
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (twoCutoffInputs P R)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (twoCutoffInputs P R) _ h
  intro k Θ N q hq hN data
  have principal := hP q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (hR N N q hq data.andE₂.andE₁) (hR N (two * N) q hq data.andE₂.andE₂)))

private theorem transfer_retained_pair
    (P : {k : ℕ} → PTm k → PTm k → PTm k → Fm PTm k)
    (Rold Rnew : {k : ℕ} → PTm k → PTm k → PTm k → Fm PTm k)
    (step : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N M q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] Rnew N M q) → (Θ ⊢[PRAAx] Rold N M q))
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (twoCutoffInputs P Rnew)) :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (twoCutoffInputs P Rold) := by
  apply transfer_report_inputs (twoCutoffInputs P Rold) (twoCutoffInputs P Rnew) h
  intro k Θ N q hq _ data
  exact .andI data.andE₁ (.andI (step N N q hq data.andE₂.andE₁) (step N (two * N) q hq data.andE₂.andE₂))

open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalRealBand (remainingReport two_cutoff_certificates_of_remaining
  remainingReportOutsideUniformPole two_cutoff_certificates_outside_uniform_pole)
open RetainedReportRightStripScan (leftMinimum reportOrdinalsAccepted_of_left)

/-- At both report cutoffs the principal scan tests the nodes left over
after the right strip, pole collar, real-axis and real-band estimates.
The retained nonprincipal scan tests vertices strictly left of the right strip. -/
def remainingReportInputs {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@remainingReport) (fun N M q => leftMinimum q (reportJT q M) (reportLT N)) N q

/-- The restricted inputs at both cutoffs certify the complete original
grids and suffice for the closed GRH judgment in object iPRA. -/
theorem grh_of_remaining_report_inputs
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputs)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => two_cutoff_certificates_of_remaining q N)
    (fun N M q => reportOrdinalsAccepted_of_left N M q) h

/-- At both literal cutoffs it suffices to check the retained vertices
outside the paid axis and off-axis collars. -/
def remainingReportInputsOutsideCollars {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@remainingReport)
    (fun N M q => RetainedReportCollarScan.remaining q (reportJT q M) (reportLT N)) N q

/-- The original principal tests and the reduced retained scans suffice
for the closed object GRH judgment. -/
theorem grh_of_reports_outside_collars
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideCollars)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => two_cutoff_certificates_of_remaining q N)
    (fun N M q => RetainedReportCollarScan.report_accepted N M q) h

/-- At both literal cutoffs the principal test omits the uniform pole
collar and the retained test uses the paid geometric axis condition. -/
def remainingReportInputsAfterPoleAndAxisPayment {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@remainingReportOutsideUniformPole)
    (@RetainedReportCollarScan.remainingAfterAxisPayment) N q

/-- The remaining tests at the two original cutoffs suffice for the closed
object GRH judgment after the uniform pole and axis payments. -/
theorem grh_of_reports_after_pole_and_axis_payment
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsAfterPoleAndAxisPayment)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => two_cutoff_certificates_outside_uniform_pole q N)
    (fun N M q => RetainedReportCollarScan.report_accepted_after_axis_payment N M q) h

/-- Keep the original retained axis payment and the two principal tests
outside the pole and paid nonzero-ordinate neighborhoods. -/
def remainingReportInputsOutsideOrdinateBands {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalRealBand.remainingReportOutsideOrdinateBand)
    (@RetainedReportCollarScan.remainingAfterAxisPayment) N q

/-- The two restricted principal reports and the retained axis reports suffice
for the original closed-sequent GRH implication. -/
theorem grh_of_reports_outside_ordinate_bands
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideOrdinateBands)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalRealBand.two_cutoff_certificates_outside_ordinate_band q N)
    (fun N M q => RetainedReportCollarScan.report_accepted_after_axis_payment N M q) h

/-- Both literal cutoffs require only their principal left-strip test and
the retained test in columns strictly to the left of real part one. -/
def remainingReportInputsStrictLeft {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalLeftStripReport.remainingReport)
    (fun N M q => RetainedReportRightStripScan.strictLeftMinimum q (reportJT q M) (reportLT N)) N q

/-- The remaining left tests at both original cutoffs imply the closed
object GRH judgment. -/
theorem grh_of_strict_left_reports
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsStrictLeft)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalLeftStripReport.two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted N M q) h

/-- At both original cutoffs, retain the principal left test and only
the columns before the computed first covered retained column. -/
def remainingReportInputsAtFrontier {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalLeftStripReport.remainingReport)
    (@RetainedStrictLeftReport.remainingReport) N q

/-- The uniform left reports at the exact retained frontier suffice for
the closed object GRH sequent. -/
theorem grh_of_reports_at_frontier
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsAtFrontier)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_strict_left_reports (transfer_retained_pair _ _ _
    (fun N M q => RetainedStrictLeftReport.strict_left_of_remaining N M q) h)

/-- At each literal cutoff, the retained point test is restricted both
by the integer frontier and by the modulus-only disk around one. -/
def remainingReportInputsOutsideLocalAxis {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalLeftStripReport.remainingReport)
    (@RetainedStrictLeftReport.remainingOutsideAxis) N q

theorem grh_of_reports_outside_local_axis
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideLocalAxis)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_reports_at_frontier (transfer_retained_pair _ _ _
    (fun N M q => RetainedStrictLeftReport.remaining_of_outside_axis N M q) h)

/-- The two original retained scans need only the columns before
their integer frontiers that also miss the fixed disk and ordinate band. -/
def remainingReportInputsOutsideLowBand {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalLeftStripReport.remainingReport)
    (@RetainedStrictLeftReport.remainingOutsideLowBand) N q

theorem grh_of_reports_outside_low_band
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideLowBand)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_reports_outside_local_axis (transfer_retained_pair _ _ _
    (fun N M q => RetainedStrictLeftReport.outside_axis_of_low_band N M q) h)

/-- At both original cutoffs use the principal near-real report and
the retained intersection of the exact frontier, the axis disk
exterior, and the low-ordinate strip exterior. -/
def remainingReportInputsOutsideNearRealRegions {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalNearRealReport.remainingReport)
    (@RetainedStrictLeftReport.remainingOutsideLowBand) N q

theorem grh_of_reports_outside_near_real_regions
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideNearRealRegions)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalNearRealReport.two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted_of_outside_low_band N M q) h

/-- At each literal cutoff the retained hypothesis omits the
height-independent near-real band for moduli three, four and six. -/
def remainingReportInputsOutsideSmallBand {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.remainingReport)
    (@RetainedStrictLeftReport.remainingOutsideSmallBand) N q

theorem grh_of_reports_outside_small_modulus_band
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideSmallBand)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalAllModuliRealReport.two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted_of_small_band N M q) h

/-- Both literal cutoffs use the fixed principal chart at every positive modulus
and the exact retained real-chart widths for moduli three, four and six. -/
def remainingReportInputsOutsideFixedBands {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport)
    (@RetainedStrictLeftReport.remainingOutsideExactSmallBand) N q

theorem grh_of_reports_outside_fixed_bands
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideFixedBands)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalAllModuliRealReport.fixed_two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted_of_exact_small_band N M q) h

/-- Both original modulus-five tests omit their complete fixed-chart band
on top of the principal and the three two-unit report reductions. -/
def remainingReportInputsOutsideFourUnitBand {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport)
    (@RetainedStrictLeftReport.remainingOutsideFourUnitBand) N q

theorem grh_of_reports_outside_four_unit_band
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideFourUnitBand)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_reports_outside_fixed_bands (transfer_retained_pair _ _ _
    (fun N M q => RetainedStrictLeftReport.exact_small_band_of_four_unit_band N M q) h)

/-- The original branch at N and 2N omits all four certified four-unit
moduli from their literal fixed-width real bands. -/
def remainingReportInputsOutsideFourUnitBands {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport)
    (@RetainedStrictLeftReport.remainingOutsideFourUnitBands) N q

theorem grh_of_reports_outside_four_unit_bands
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideFourUnitBands)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_reports_outside_four_unit_band (transfer_retained_pair _ _ _
    (fun N M q => RetainedStrictLeftReport.four_unit_band_of_composite_bands N M q) h)

/-- Both original cutoffs use the fixed principal chart and omit every
retained point in the common signed band at moduli 3, 4, 5, 6, 8, 10 and 12. -/
def remainingReportInputsOutsideSmallOrdinate {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport)
    (@RetainedStrictLeftReport.remainingOutsideSmallOrdinate) N q

theorem grh_of_reports_outside_small_ordinate
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideSmallOrdinate)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalAllModuliRealReport.fixed_two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted_of_small_ordinate N M q) h

/-- Both original cutoffs use the stronger principal chart test and omit every
retained point in the widened signed band at moduli 3, 4, 5, 6, 8, 10 and 12. -/
def remainingReportInputsOutsideWideOrdinate {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.strongerRemainingReport)
    (@RetainedStrictLeftReport.remainingOutsideWideOrdinate) N q

theorem grh_of_reports_outside_wide_ordinate
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsOutsideWideOrdinate)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalAllModuliRealReport.stronger_two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted_of_wide_ordinate N M q) h

/-- The two literal reports use the strongest active principal test
and the common signed band on the seven retained moduli. -/
def remainingReportInputsWithActivePrincipal {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.strongerActiveReport)
    (@RetainedStrictLeftReport.remainingOutsideWideOrdinate) N q

theorem grh_of_reports_with_active_principal
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsWithActivePrincipal)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalAllModuliRealReport.stronger_active_two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted_of_wide_ordinate N M q) h

/-- At both cutoffs discharge the wider principal band whenever the
actual modulus is a prime power recognized by the arithmetic test. -/
def remainingReportInputsWithComputedPrincipal {n : ℕ} (N q : PTm n) : Fm PTm n :=
  twoCutoffInputs (@CountedDiskPrincipalAllModuliRealReport.computedPowerReport)
    (@RetainedStrictLeftReport.remainingOutsideWideOrdinate) N q

theorem grh_of_reports_with_computed_principal
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] reportInputFormula (@remainingReportInputsWithComputedPrincipal)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_two_cutoff_pair _ _ (fun q N => CountedDiskPrincipalAllModuliRealReport.computed_power_two_cutoff_certificates q N)
    (fun N M q => RetainedStrictLeftReport.report_accepted_of_wide_ordinate N M q) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronGRHEndpoint
