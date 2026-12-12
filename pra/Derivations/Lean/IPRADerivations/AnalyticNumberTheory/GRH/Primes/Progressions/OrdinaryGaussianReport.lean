import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianShared

/-! Read the height bound directly from the report rectangle.
The same integer part works for every crossing at that cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalL1 (rawDen)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedCrossedRootBin (absoluteOrdinate crossed_bin_bounds)
open RHRootGuardExclusion (roots rectS rectU rootContext rect_geometry root_interior)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem report_ordinate (n₀ y : PTm n) (hn : Γ ⊢[PRAAx] le (num 100) n₀) :
    let J := Syn.shift (reportJT one y)
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    rootContext Γ n₀ y one ⊢[PRAAx] le (absoluteOrdinate r) (succ J*rawDen r) := by
  intro J r
  have geo := (rect_geometry n₀ y one hn (le_refl one)).andE₂.andE₂
  have hu : rootContext Γ n₀ y one ⊢[PRAAx]
      le (Syn.shift (rectU n₀ y one)) (Syn.shift (rectS n₀ y one)*succ J) := by
    have h : rootContext Γ n₀ y one ⊢[PRAAx] _ := (Order.shift_le geo).wk.wk.wk
    simpa only [J, Syn.shift, PTm.subst_mul, PTm.subst_succ] using h
  have h := crossed_bin_bounds J _ _ _ r hu (root_interior n₀ y one hn (le_refl one))
  ipra_rcases h as ⟨a,_,b⟩
  ipra_le 𝔞 (rawDen r)*sl a + sl b + 1

theorem report_window (n₀ y : PTm n) (D V W : PTm (n+1)) (hn : Γ ⊢[PRAAx] le (num 100) n₀) :
    let T := Syn.shift (reportLT n₀)
    let J := Syn.shift (reportJT one y)
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    let A := tilt (base T (succ J)) D
    (rootContext Γ n₀ y one ⊢[PRAAx] le one D) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le one V) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le (two*A*W) (two*A*V+V)) →
    (rootContext Γ n₀ y one ⊢[PRAAx]
      windowExceeds A (denominator D) V W T (rawDen r) (rootAbscissa J r) (absoluteOrdinate r)) := by
  intro T J r A hd hv hw
  exact tilted_crossing n₀ y (succ J) D V W hd hv (report_ordinate n₀ y hn) hw

#print axioms report_ordinate
#print axioms report_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
