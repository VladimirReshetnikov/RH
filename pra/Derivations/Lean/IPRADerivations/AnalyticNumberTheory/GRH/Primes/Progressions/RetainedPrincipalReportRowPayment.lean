import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAggregate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronLogPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronReportArithmetic

/-! The exact principal row fits the reserved finite error at report precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportRowPayment

open_ipra
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrimePowerCutoffTable (retainedCount)
open RetainedCharacterPerronAggregate (principalRetainedRowError)
open RetainedCharacterPerronLogPayment (retained_log_mesh_payment)
open RetainedCharacterPerronReportArithmetic (principal_report_log_mesh report_unsmoothing_scale)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator)
open RetainedPrincipalFiniteEulerSchedule (sampleClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original smoothing width is paid on the report root scale, and
the active principal logarithm retiming fits three units. -/
theorem principal_report_retained_payment (N q y X D : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*N))
    (hq : Γ ⊢[PRAAx] le one q)
    (hcount : Γ ⊢[PRAAx] le (retainedCount y) D) :
    let p := sampleClock q (reportJT q y) (reportLT N)
    let E := rowErrorDenominator p X D
    let S := succ (isqrt y)*(reportLT N*reportLT N)
    Γ ⊢[PRAAx] le (principalRetainedRowError p y (reportHT y) X D) (E*(two*S+num 3)) := by
  intro p E S
  have smooth := mul_le_mul_right E (report_unsmoothing_scale N y hy hyn)
  have logarithms := retained_log_mesh_payment p y X D (principal_report_log_mesh N q y hq) hcount
  have align : Γ ⊢[PRAAx] (two*S)*E+num 3*E ≐ E*(two*S+num 3) := by ipra_ring
  exact le_congr (.eqRefl _) align (add_le_add₂ smooth logarithms)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalReportRowPayment
