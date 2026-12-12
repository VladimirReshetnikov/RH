import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeak

/-! Use an inverse variance independent of the grid and of the number
of candidate roots. The full peak window stays inside the range
where the crossed entry gives excess. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalL1 (rawDen)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedCrossedRootBin (absoluteOrdinate crossed_bin_bounds)
open RHRootGuardExclusion (roots rectS rectU rootContext rect_geometry root_interior)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def peakScale (T H : PTm n) := one+num 1024*T+num 32*T*H*H

theorem peak_upper (T H D R V W x : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] le x (two*D))
    (hw : Γ ⊢[PRAAx] nearPeak (peakScale T H) D R V W x) :
    Γ ⊢[PRAAx] le (num 256*T*W) (num 256*T*V+V) := by
  let C := peakScale T H
  have hc : Γ ⊢[PRAAx] le one C := by
    unfold C peakScale
    ipra_le!
  have hh : Γ ⊢[PRAAx] le (num 1024*T) C := by
    unfold C peakScale
    ipra_le!
  have h := hw.andE₂
  apply Common.mul_cancel_le (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (Common.one_le_mul (num 4) R (by ipra_le!) hr) hc) hd)
  unfold C at hc hh ⊢
  ipra_le 256*𝔞 T*sl h+1024*𝔞 T*𝔞 R*𝔞 V*sl hx+
    𝔞 D*𝔞 V*(4*𝔞 R*sl hh+𝔞 T*(2048*sl hr+1792))

theorem peak_crossing (n₀ y : PTm n) (D R V W x : PTm (n+1))
    (hn : Γ ⊢[PRAAx] le (num 100) n₀) :
    let T := Syn.shift (reportLT n₀)
    let J := Syn.shift (reportJT one y)
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    let C := peakScale T (succ J)
    (rootContext Γ n₀ y one ⊢[PRAAx] le one D) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le one R) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le one V) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le x (two*D)) →
    (rootContext Γ n₀ y one ⊢[PRAAx] nearPeak C D R V W x) →
    (rootContext Γ n₀ y one ⊢[PRAAx]
      windowExceeds C one V W T (rawDen r) (rootAbscissa J r) (absoluteOrdinate r)) := by
  intro T J r C hd hr hv hx hw
  have hy := report_ordinate n₀ y hn
  refine window_at_crossing n₀ y C one V W (le_refl _) hv ?_ ?_
    (peak_upper T (succ J) D R V W x hd hr hx hw)
  · unfold C peakScale
    ipra_le!
  · unfold C peakScale
    ipra_le 32*𝔞 T*(𝔞 (succ J)*𝔞 (rawDen r)+𝔞 (absoluteOrdinate r))*sl hy+
      (1+1024*𝔞 T)*𝔞 (rawDen r)*𝔞 (rawDen r)

#print axioms peak_upper
#print axioms peak_crossing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
