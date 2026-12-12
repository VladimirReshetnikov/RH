import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardExclusion
import IPRADerivations.Core.OrderCertificates

/-! Gaussian smoothing at a crossed root of the ordinary report.
For β = x/D, |γ| = y/D and c = 1/C, the growth exponent at w=1 is
β − 1 + c ((1−β)² − γ²)/2. Use δ = 1/(256 T) and clear denominators
in the test that this exponent exceeds −1/2 + 9δ. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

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

def floor (T y : PTm n) := one+num 32*T*y*y

def exceeds (T C D x y : PTm n) :=
  lt ((num 128*T+num 9)*(two*C*D*D)+num 256*T*y*y)
    (num 256*T*(two*C*D*x+ad D x*ad D x))

theorem rate (T C D x y : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] lt ((num 8*T+one)*D) ((num 16*T)*x))
    (h : Γ ⊢[PRAAx] le (floor T y) C) :
    Γ ⊢[PRAAx] exceeds T C D x y := by
  have m : Γ ⊢[PRAAx] le (floor T y) (C*D*D) := by
    ipra_le sl h + 𝔞 C*(𝔞 D+1)*sl hd
  unfold floor at m
  unfold exceeds
  ipra_le 32*𝔞 C*𝔞 D*sl root + 8*sl m + 32*𝔞 C*𝔞 D + 6*𝔞 C*𝔞 D*𝔞 D +
    256*𝔞 T*𝔞 (ad D x)*𝔞 (ad D x) + 7

theorem at_crossing (n₀ y : PTm n) (C : PTm (n+1)) :
    let T := Syn.shift (reportLT n₀)
    let J := Syn.shift (reportJT one y)
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    (rootContext Γ n₀ y one ⊢[PRAAx] le (floor T (absoluteOrdinate r)) C) →
    (rootContext Γ n₀ y one ⊢[PRAAx]
      exceeds T C (rawDen r) (rootAbscissa J r) (absoluteOrdinate r)) := by
  intro T J r h
  exact rate T C _ _ _ (raw_den_positive r) Prf.hyp0 h

/-- For w = W/V the rate at (u,v) beats that at (x,y) by at
least 1/(2CD²). The common term −w cancels before clearing. -/
def ahead (C D W V x y u v : PTm n) :=
  le (two*C*W*D*x + V*(ad D x*ad D x+v*v+one))
    (two*C*W*D*u + V*(ad D u*ad D u+y*y))

theorem larger_real (C D W V x y u v : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le V (two*W))
    (hc : Γ ⊢[PRAAx] le (ad D x*ad D x+v*v+one) C)
    (h : Γ ⊢[PRAAx] lt x u) :
    Γ ⊢[PRAAx] ahead C D W V x y u v := by
  unfold ahead
  ipra_le 2*𝔞 C*𝔞 W*𝔞 D*sl h + 𝔞 C*𝔞 D*sl hw + 𝔞 V*𝔞 C*sl hd + 𝔞 V*sl hc +
    𝔞 V*(𝔞 (ad D u)*𝔞 (ad D u)+𝔞 y*𝔞 y)

theorem lower_ordinate (C D W V x y v : PTm n) (h : Γ ⊢[PRAAx] lt v y) :
    Γ ⊢[PRAAx] ahead C D W V x y x v := by
  unfold ahead
  ipra_le 𝔞 V*((𝔞 y+𝔞 v+1)*sl h+2*𝔞 v)

#print axioms larger_real
#print axioms lower_ordinate
#print axioms rate
#print axioms at_crossing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
