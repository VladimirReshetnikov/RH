import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianRates

/-! Gaussian crossing throughout a rational window. The lower bound
on the abscissa lets us use only the upper endpoint of the window,
without any upper bound on the true abscissa. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalL1 (rawDen raw_den_positive)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedCrossedRootBin (absoluteOrdinate)
open RHRootGuardExclusion (roots rootContext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear the denominator 256 T · 2 A D² V in
(x/D − 1) W/V + P ((D−x)²−y²)/(2 A D²) > −1/2 + 8/(256 T). -/
def windowExceeds (A P V W T D x y : PTm n) :=
  lt (num 256*T*(two*A*D*D*W+P*V*y*y)+num 8*(two*A*D*D*V))
    (num 256*T*(two*A*D*x*W+P*V*ad D x*ad D x)+num 128*T*(two*A*D*D*V))

private theorem window_margin (V W T : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hw : Γ ⊢[PRAAx] le (num 256*T*W) (num 256*T*V+V)) :
    Γ ⊢[PRAAx] le (num 256*T*W+num 25*V) (num 256*T*V+num 32*W) := by
  ipra_cases (le_total W V) as [lo,hi] with [ht,hw]
  · ipra_le 256*sl ht*sl lo + 224*sl lo + 7*𝔞 V
  · ipra_le sl hw + 32*sl hi + 6*𝔞 V

theorem window_rate (A P V W T D x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hp : Γ ⊢[PRAAx] le one P)
    (hv : Γ ⊢[PRAAx] le one V) (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] le P A)
    (root : Γ ⊢[PRAAx] lt ((num 8*T+one)*D) ((num 16*T)*x))
    (hy : Γ ⊢[PRAAx] le (num 32*T*P*y*y) (A*D*D))
    (hw : Γ ⊢[PRAAx] le (num 256*T*W) (num 256*T*V+V)) :
    Γ ⊢[PRAAx] windowExceeds A P V W T D x y := by
  have margin := window_margin V W T ht hw
  unfold windowExceeds
  ipra_le 32*𝔞 A*𝔞 D*𝔞 W*(sl root+1) + 8*𝔞 V*sl hy + 𝔞 A*𝔞 D*𝔞 D*sl margin +
    256*𝔞 T*𝔞 P*𝔞 V*𝔞 (ad D x)*𝔞 (ad D x) +
    (sl ha+sl hp)*𝔞 D*𝔞 D*𝔞 V + sl hd*(𝔞 D+1)*𝔞 V + sl hv

theorem window_at_crossing (n₀ y : PTm n) (A P V W : PTm (n+1)) :
    let T := Syn.shift (reportLT n₀)
    let J := Syn.shift (reportJT one y)
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    let D := rawDen r
    let Y := absoluteOrdinate r
    (rootContext Γ n₀ y one ⊢[PRAAx] le one P) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le one V) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le P A) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le (num 32*T*P*Y*Y) (A*D*D)) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le (num 256*T*W) (num 256*T*V+V)) →
    (rootContext Γ n₀ y one ⊢[PRAAx] windowExceeds A P V W T D (rootAbscissa J r) Y) := by
  intro T J r D Y hp hv ha hy hw
  have ht : rootContext Γ n₀ y one ⊢[PRAAx] le one T := by
    unfold T Syn.shift reportLT
    rw [Foundations.StrictBinaryLength.subst_strictBinaryLength]
    exact Foundations.StrictBinaryLength.strictBinaryLength_positive _
  exact window_rate A P V W T D _ Y (raw_den_positive r) hp hv ht ha Prf.hyp0 hy hw

#print axioms window_rate
#print axioms window_at_crossing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
