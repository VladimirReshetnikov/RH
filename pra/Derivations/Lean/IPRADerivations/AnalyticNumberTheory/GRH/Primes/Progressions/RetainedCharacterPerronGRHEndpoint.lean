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

private abbrev reportCutoff : PTm 3 := Syn.shift (cutoffTm (var 0 : PTm 2))
private abbrev reportModulus : PTm 3 := Syn.shift (degreeTm (var 1 : PTm 2))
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
private theorem shifted_report_modulus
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

open OneSidedReportScaleTerms (reportJT reportLT)
open CountedDiskPrincipalRealBand (remainingReport two_cutoff_certificates_of_remaining
  remainingReportOutsideUniformPole two_cutoff_certificates_outside_uniform_pole)
open RetainedReportRightStripScan (leftMinimum reportOrdinalsAccepted_of_left)

/-- At both report cutoffs the principal scan tests the nodes left over
after the right strip, pole collar, real-axis and real-band estimates.
The retained nonprincipal scan tests vertices strictly left of the right strip. -/
def remainingReportInputs {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (remainingReport q N N ⋏ remainingReport q N (two*N)) ⋏
    leftMinimum q (reportJT q N) (reportLT N) ⋏
    leftMinimum q (reportJT q (two*N)) (reportLT N)

/-- The restricted inputs at both cutoffs certify the complete original
grids and suffice for the closed GRH judgment in object iPRA. -/
theorem grh_of_remaining_report_inputs
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputs reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_shifted_report_certificates
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have data : Δ ⊢[PRAAx] remainingReportInputs N q := (inputs.allOpen.wk.wk.impE hd).impE hs
  have geometry := shifted_report_modulus hd hs
  have hq := geometry.andE₂.andE₁
  have principal := two_cutoff_certificates_of_remaining q N hq geometry.andE₁ data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (reportOrdinalsAccepted_of_left N N q hq data.andE₂.andE₁)
      (reportOrdinalsAccepted_of_left N (two*N) q hq data.andE₂.andE₂)))

/-- At both literal cutoffs it suffices to check the retained vertices
outside the paid axis and off-axis collars. -/
def remainingReportInputsOutsideCollars {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (remainingReport q N N ⋏ remainingReport q N (two*N)) ⋏
    RetainedReportCollarScan.remaining q (reportJT q N) (reportLT N) ⋏
    RetainedReportCollarScan.remaining q (reportJT q (two*N)) (reportLT N)

/-- The original principal tests and the reduced retained scans suffice
for the closed object GRH judgment. -/
theorem grh_of_reports_outside_collars
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideCollars reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_shifted_report_certificates
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have data : Δ ⊢[PRAAx] remainingReportInputsOutsideCollars N q := (inputs.allOpen.wk.wk.impE hd).impE hs
  have geometry := shifted_report_modulus hd hs
  have hq := geometry.andE₂.andE₁
  have principal := two_cutoff_certificates_of_remaining q N hq geometry.andE₁ data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedReportCollarScan.report_accepted N N q hq data.andE₂.andE₁)
      (RetainedReportCollarScan.report_accepted N (two*N) q hq data.andE₂.andE₂)))

/-- At both literal cutoffs the principal test omits the uniform pole
collar and the retained test uses the paid geometric axis condition. -/
def remainingReportInputsAfterPoleAndAxisPayment {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (remainingReportOutsideUniformPole q N N ⋏ remainingReportOutsideUniformPole q N (two*N)) ⋏
    RetainedReportCollarScan.remainingAfterAxisPayment N N q ⋏
    RetainedReportCollarScan.remainingAfterAxisPayment N (two*N) q

/-- The remaining tests at the two original cutoffs suffice for the closed
object GRH judgment after the uniform pole and axis payments. -/
theorem grh_of_reports_after_pole_and_axis_payment
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsAfterPoleAndAxisPayment reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_shifted_report_certificates
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have data : Δ ⊢[PRAAx] remainingReportInputsAfterPoleAndAxisPayment N q :=
    (inputs.allOpen.wk.wk.impE hd).impE hs
  have geometry := shifted_report_modulus hd hs
  have hq := geometry.andE₂.andE₁
  have principal := two_cutoff_certificates_outside_uniform_pole q N hq geometry.andE₁ data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedReportCollarScan.report_accepted_after_axis_payment N N q hq data.andE₂.andE₁)
      (RetainedReportCollarScan.report_accepted_after_axis_payment N (two*N) q hq data.andE₂.andE₂)))

/-- Keep the original retained axis payment and the two principal tests
outside the pole and paid nonzero-ordinate neighborhoods. -/
def remainingReportInputsOutsideOrdinateBands {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalRealBand.remainingReportOutsideOrdinateBand q N N ⋏ CountedDiskPrincipalRealBand.remainingReportOutsideOrdinateBand q N (two*N)) ⋏
    RetainedReportCollarScan.remainingAfterAxisPayment N N q ⋏
    RetainedReportCollarScan.remainingAfterAxisPayment N (two*N) q

/-- The two restricted principal reports and the retained axis reports suffice
for the original closed-sequent GRH implication. -/
theorem grh_of_reports_outside_ordinate_bands
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideOrdinateBands reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_shifted_report_certificates
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have data : Δ ⊢[PRAAx] remainingReportInputsOutsideOrdinateBands N q :=
    (inputs.allOpen.wk.wk.impE hd).impE hs
  have geometry := shifted_report_modulus hd hs
  have hq := geometry.andE₂.andE₁
  have principal := CountedDiskPrincipalRealBand.two_cutoff_certificates_outside_ordinate_band q N hq geometry.andE₁ data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedReportCollarScan.report_accepted_after_axis_payment N N q hq data.andE₂.andE₁)
      (RetainedReportCollarScan.report_accepted_after_axis_payment N (two*N) q hq data.andE₂.andE₂)))

/-- Both literal cutoffs require only their principal left-strip test and
the retained test in columns strictly to the left of real part one. -/
def remainingReportInputsStrictLeft {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalLeftStripReport.remainingReport q N N ⋏
   CountedDiskPrincipalLeftStripReport.remainingReport q N (two*N)) ⋏
    RetainedReportRightStripScan.strictLeftMinimum q (reportJT q N) (reportLT N) ⋏
    RetainedReportRightStripScan.strictLeftMinimum q (reportJT q (two*N)) (reportLT N)

/-- The remaining left tests at both original cutoffs imply the closed
object GRH judgment. -/
theorem grh_of_strict_left_reports
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsStrictLeft reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_shifted_report_certificates
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have data : Δ ⊢[PRAAx] remainingReportInputsStrictLeft N q := (inputs.allOpen.wk.wk.impE hd).impE hs
  have geometry := shifted_report_modulus hd hs
  have hq := geometry.andE₂.andE₁
  have principal := CountedDiskPrincipalLeftStripReport.two_cutoff_certificates q N hq geometry.andE₁ data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted N (two*N) q hq data.andE₂.andE₂)))

/-- At both original cutoffs, retain the principal left test and only
the columns before the computed first covered retained column. -/
def remainingReportInputsAtFrontier {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalLeftStripReport.remainingReport q N N ⋏
   CountedDiskPrincipalLeftStripReport.remainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingReport N N q ⋏
    RetainedStrictLeftReport.remainingReport N (two*N) q

/-- The uniform left reports at the exact retained frontier suffice for
the closed object GRH sequent. -/
theorem grh_of_reports_at_frontier
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsAtFrontier reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_strict_left_reports
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  have data : Δ ⊢[PRAAx] remainingReportInputsAtFrontier N q := (inputs.allOpen.wk.wk.impE hd).impE hs
  have hq := (shifted_report_modulus hd hs).andE₂.andE₁
  exact .andI data.andE₁ (.andI
    (RetainedStrictLeftReport.strict_left_of_remaining N N q hq data.andE₂.andE₁)
    (RetainedStrictLeftReport.strict_left_of_remaining N (two*N) q hq data.andE₂.andE₂))

/-- At each literal cutoff, the retained point test is restricted both
by the integer frontier and by the modulus-only disk around one. -/
def remainingReportInputsOutsideLocalAxis {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalLeftStripReport.remainingReport q N N ⋏
   CountedDiskPrincipalLeftStripReport.remainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideAxis N N q ⋏
    RetainedStrictLeftReport.remainingOutsideAxis N (two*N) q

private theorem transfer_report_inputs
    (old new : {k : ℕ} → PTm k → PTm k → Fm PTm k)
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ new reportCutoff (var 0)))
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] new N q) → (Θ ⊢[PRAAx] old N q)) :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶ le (var 0) (isqrt reportCutoff) ⟶ old reportCutoff (var 0)) := by
  refine .impI ?_
  have inputs := h.wk.impE Prf.hyp0
  refine .allI (.impI (.impI ?_))
  let N := reportCutoff
  let q : PTm 3 := var 0
  let Δ := le q (isqrt N) :: dvd q reportModulus :: ([largeRange ⋏ sieveLargeRange] : List (Fm PTm 2)).map Fm.shift
  have hd : Δ ⊢[PRAAx] dvd q reportModulus := Prf.hyp1
  have hs : Δ ⊢[PRAAx] le q (isqrt N) := Prf.hyp0
  exact reduce N q (shifted_report_modulus hd hs).andE₂.andE₁ ((inputs.allOpen.wk.wk.impE hd).impE hs)

theorem grh_of_reports_outside_local_axis
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideLocalAxis reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_reports_at_frontier
  apply transfer_report_inputs (@remainingReportInputsAtFrontier) (@remainingReportInputsOutsideLocalAxis) h
  intro k Θ N q hq data
  exact .andI data.andE₁ (.andI
    (RetainedStrictLeftReport.remaining_of_outside_axis N N q hq data.andE₂.andE₁)
    (RetainedStrictLeftReport.remaining_of_outside_axis N (two*N) q hq data.andE₂.andE₂))

/-- The two original retained scans need only the columns before
their integer frontiers that also miss the fixed disk and ordinate band. -/
def remainingReportInputsOutsideLowBand {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalLeftStripReport.remainingReport q N N ⋏
   CountedDiskPrincipalLeftStripReport.remainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideLowBand N N q ⋏
    RetainedStrictLeftReport.remainingOutsideLowBand N (two*N) q

theorem grh_of_reports_outside_low_band
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideLowBand reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_reports_outside_local_axis
  apply transfer_report_inputs (@remainingReportInputsOutsideLocalAxis) (@remainingReportInputsOutsideLowBand) h
  intro k Θ N q hq data
  exact .andI data.andE₁ (.andI
    (RetainedStrictLeftReport.outside_axis_of_low_band N N q hq data.andE₂.andE₁)
    (RetainedStrictLeftReport.outside_axis_of_low_band N (two*N) q hq data.andE₂.andE₂))

/-- At both original cutoffs use the principal near-real report and
the retained intersection of the exact frontier, the axis disk
exterior, and the low-ordinate strip exterior. -/
def remainingReportInputsOutsideNearRealRegions {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalNearRealReport.remainingReport q N N ⋏
   CountedDiskPrincipalNearRealReport.remainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideLowBand N N q ⋏
    RetainedStrictLeftReport.remainingOutsideLowBand N (two*N) q

private theorem grh_of_report_inputs
    (test : {n : ℕ} → PTm n → PTm n → Fm PTm n)
    (reduce : ∀ {k : ℕ} {Θ : List (Fm PTm k)} (N q : PTm k),
      (Θ ⊢[PRAAx] le one q) → (Θ ⊢[PRAAx] le (num 100) N) →
      (Θ ⊢[PRAAx] test N q) → (Θ ⊢[PRAAx] acceptedReports N q))
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ test reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_shifted_report_certificates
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

theorem grh_of_reports_outside_near_real_regions
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideNearRealRegions reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (@remainingReportInputsOutsideNearRealRegions) _ h
  intro k Θ N q hq hN data
  have principal := CountedDiskPrincipalNearRealReport.two_cutoff_certificates q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted_of_outside_low_band N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted_of_outside_low_band N (two*N) q hq data.andE₂.andE₂)))

/-- At each literal cutoff the retained hypothesis omits the
height-independent near-real band for moduli three, four and six. -/
def remainingReportInputsOutsideSmallBand {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.remainingReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.remainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideSmallBand N N q ⋏
    RetainedStrictLeftReport.remainingOutsideSmallBand N (two*N) q

theorem grh_of_reports_outside_small_modulus_band
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideSmallBand reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (@remainingReportInputsOutsideSmallBand) _ h
  intro k Θ N q hq hN data
  have principal := CountedDiskPrincipalAllModuliRealReport.two_cutoff_certificates q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted_of_small_band N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted_of_small_band N (two*N) q hq data.andE₂.andE₂)))

/-- Both literal cutoffs use the fixed principal chart at every positive modulus
and the exact retained real-chart widths for moduli three, four and six. -/
def remainingReportInputsOutsideFixedBands {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideExactSmallBand N N q ⋏
    RetainedStrictLeftReport.remainingOutsideExactSmallBand N (two*N) q

theorem grh_of_reports_outside_fixed_bands
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideFixedBands reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (@remainingReportInputsOutsideFixedBands) _ h
  intro k Θ N q hq hN data
  have principal := CountedDiskPrincipalAllModuliRealReport.fixed_two_cutoff_certificates q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted_of_exact_small_band N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted_of_exact_small_band N (two*N) q hq data.andE₂.andE₂)))

/-- Both original modulus-five tests omit their complete fixed-chart band
on top of the principal and the three two-unit report reductions. -/
def remainingReportInputsOutsideFourUnitBand {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideFourUnitBand N N q ⋏
    RetainedStrictLeftReport.remainingOutsideFourUnitBand N (two*N) q

theorem grh_of_reports_outside_four_unit_band
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideFourUnitBand reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_reports_outside_fixed_bands
  apply transfer_report_inputs (@remainingReportInputsOutsideFixedBands) (@remainingReportInputsOutsideFourUnitBand) h
  intro k Θ N q hq data
  exact .andI data.andE₁ (.andI
    (RetainedStrictLeftReport.exact_small_band_of_four_unit_band N N q hq data.andE₂.andE₁)
    (RetainedStrictLeftReport.exact_small_band_of_four_unit_band N (two*N) q hq data.andE₂.andE₂))

/-- The original branch at N and 2N omits all four certified four-unit
moduli from their literal fixed-width real bands. -/
def remainingReportInputsOutsideFourUnitBands {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideFourUnitBands N N q ⋏
    RetainedStrictLeftReport.remainingOutsideFourUnitBands N (two*N) q

theorem grh_of_reports_outside_four_unit_bands
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideFourUnitBands reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_reports_outside_four_unit_band
  apply transfer_report_inputs (@remainingReportInputsOutsideFourUnitBand) (@remainingReportInputsOutsideFourUnitBands) h
  intro k Θ N q hq data
  exact .andI data.andE₁ (.andI
    (RetainedStrictLeftReport.four_unit_band_of_composite_bands N N q hq data.andE₂.andE₁)
    (RetainedStrictLeftReport.four_unit_band_of_composite_bands N (two*N) q hq data.andE₂.andE₂))

/-- Both original cutoffs use the fixed principal chart and omit every
retained point in the common signed band at moduli 3, 4, 5, 6, 8, 10 and 12. -/
def remainingReportInputsOutsideSmallOrdinate {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.fixedRemainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideSmallOrdinate N N q ⋏
    RetainedStrictLeftReport.remainingOutsideSmallOrdinate N (two*N) q

theorem grh_of_reports_outside_small_ordinate
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideSmallOrdinate reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (@remainingReportInputsOutsideSmallOrdinate) _ h
  intro k Θ N q hq hN data
  have principal := CountedDiskPrincipalAllModuliRealReport.fixed_two_cutoff_certificates q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted_of_small_ordinate N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted_of_small_ordinate N (two*N) q hq data.andE₂.andE₂)))

/-- Both original cutoffs use the stronger principal chart test and omit every
retained point in the widened signed band at moduli 3, 4, 5, 6, 8, 10 and 12. -/
def remainingReportInputsOutsideWideOrdinate {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.strongerRemainingReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.strongerRemainingReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideWideOrdinate N N q ⋏
    RetainedStrictLeftReport.remainingOutsideWideOrdinate N (two*N) q

theorem grh_of_reports_outside_wide_ordinate
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsOutsideWideOrdinate reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (@remainingReportInputsOutsideWideOrdinate) _ h
  intro k Θ N q hq hN data
  have principal := CountedDiskPrincipalAllModuliRealReport.stronger_two_cutoff_certificates q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted_of_wide_ordinate N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted_of_wide_ordinate N (two*N) q hq data.andE₂.andE₂)))

/-- The two literal reports use the strongest active principal test
and the common signed band on the seven retained moduli. -/
def remainingReportInputsWithActivePrincipal {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.strongerActiveReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.strongerActiveReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideWideOrdinate N N q ⋏
    RetainedStrictLeftReport.remainingOutsideWideOrdinate N (two*N) q

theorem grh_of_reports_with_active_principal
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsWithActivePrincipal reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (@remainingReportInputsWithActivePrincipal) _ h
  intro k Θ N q hq hN data
  have principal := CountedDiskPrincipalAllModuliRealReport.stronger_active_two_cutoff_certificates q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted_of_wide_ordinate N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted_of_wide_ordinate N (two*N) q hq data.andE₂.andE₂)))

/-- At both cutoffs discharge the wider principal band whenever the
actual modulus is a prime power recognized by the arithmetic test. -/
def remainingReportInputsWithComputedPrincipal {n : ℕ} (N q : PTm n) : Fm PTm n :=
  (CountedDiskPrincipalAllModuliRealReport.computedPowerReport q N N ⋏
   CountedDiskPrincipalAllModuliRealReport.computedPowerReport q N (two*N)) ⋏
    RetainedStrictLeftReport.remainingOutsideWideOrdinate N N q ⋏
    RetainedStrictLeftReport.remainingOutsideWideOrdinate N (two*N) q

theorem grh_of_reports_with_computed_principal
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      Fm.all (dvd (var 0) reportModulus ⟶
        le (var 0) (isqrt reportCutoff) ⟶ remainingReportInputsWithComputedPrincipal reportCutoff (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH := by
  apply grh_of_report_inputs (@remainingReportInputsWithComputedPrincipal) _ h
  intro k Θ N q hq hN data
  have principal := CountedDiskPrincipalAllModuliRealReport.computed_power_two_cutoff_certificates q N hq hN data.andE₁
  exact .andI principal.andE₁ (.andI principal.andE₂
    (.andI (RetainedStrictLeftReport.report_accepted_of_wide_ordinate N N q hq data.andE₂.andE₁)
      (RetainedStrictLeftReport.report_accepted_of_wide_ordinate N (two*N) q hq data.andE₂.andE₂)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronGRHEndpoint
