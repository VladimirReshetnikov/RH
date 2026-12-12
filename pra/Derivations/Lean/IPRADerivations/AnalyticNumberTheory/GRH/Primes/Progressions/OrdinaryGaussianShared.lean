import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianTilt
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianTail

/-! Fix the integer part of the inverse variance using only the
report length and a bound on the crossed ordinate. Then the grid
may be refined without increasing the cutoff for the tail. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalL1 (rawDen)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedCrossedRootBin (absoluteOrdinate)
open RHRootGuardExclusion (roots rootContext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def base (T H : PTm n) := one+num 128*T+num 32*T*H*H

theorem grid_positive (D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (denominator D) := by
  unfold denominator scale
  ipra_le 8*(𝔞 D+1)*sl hd+7

private theorem upper (A B V W : PTm n)
    (h : Γ ⊢[PRAAx] le B A) (hw : Γ ⊢[PRAAx] le (A*W) (A*V+V)) :
    Γ ⊢[PRAAx] le (B*W) (B*V+V) := by
  ipra_cases (le_total W V) as [a,b] with [h,hw]
  · ipra_le 𝔞 B*sl a + 𝔞 V
  · ipra_le sl hw + sl b*sl h

/-- The grid denominator D need not be the raw denominator of
the crossed entry. H is an upper bound on its absolute ordinate. -/
theorem tilted_crossing (n₀ y : PTm n) (H D V W : PTm (n+1)) :
    let T := Syn.shift (reportLT n₀)
    let J := Syn.shift (reportJT one y)
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    let A := tilt (base T H) D
    let P := denominator D
    (rootContext Γ n₀ y one ⊢[PRAAx] le one D) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le one V) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le (absoluteOrdinate r) (H*rawDen r)) →
    (rootContext Γ n₀ y one ⊢[PRAAx] le (two*A*W) (two*A*V+V)) →
    (rootContext Γ n₀ y one ⊢[PRAAx]
      windowExceeds A P V W T (rawDen r) (rootAbscissa J r) (absoluteOrdinate r)) := by
  intro T J r A P hd hv hy hw
  have hp := grid_positive D hd
  refine window_at_crossing n₀ y A P V W hp hv ?_ ?_ (upper _ _ _ _ ?_ hw)
  · unfold A tilt base P
    ipra_le (128+32*𝔞 H*𝔞 H)*𝔞 T*𝔞 (denominator D)+1
  · unfold A tilt base P
    ipra_le 32*𝔞 T*𝔞 (denominator D)*(𝔞 H*𝔞 (rawDen r)+𝔞 (absoluteOrdinate r))*sl hy +
      ((1+128*𝔞 T)*𝔞 (denominator D)+1)*𝔞 (rawDen r)*𝔞 (rawDen r)
  · unfold A tilt base
    ipra_le 256*𝔞 T*sl hp+(2+64*𝔞 T*𝔞 H*𝔞 H)*𝔞 (denominator D)+2

/-- The test on y/d is independent of the choice of grid D. -/
theorem tilted_tail (C D d W V x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le x (two*d))
    (hw : Γ ⊢[PRAAx] le (two*tilt C D*W) (two*tilt C D*V+V))
    (hy : Γ ⊢[PRAAx] le ((one+num 12*(C+one))*d*d) (y*y)) :
    let A := tilt C D
    let P := denominator D
    Γ ⊢[PRAAx] le (two*(two*A*d*x*W + P*V*ad d x*ad d x + two*A*d*d*V) + P*V*y*y)
      (two*(two*A*d*d*W + P*V*y*y) + P*V*d*d) := by
  intro A P
  refine quadratic_half C P A d W V x y hx ?_ ?_ hy
  · have e : Γ ⊢[PRAAx] le one (two*tilt C D) := by
      unfold tilt
      ipra_le 2*𝔞 C*𝔞 (denominator D)+1
    ipra_le sl (upper _ _ _ _ e hw)
  · unfold A tilt P
    ipra_le sl (grid_positive D hd)

#print axioms tilted_crossing
#print axioms tilted_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
