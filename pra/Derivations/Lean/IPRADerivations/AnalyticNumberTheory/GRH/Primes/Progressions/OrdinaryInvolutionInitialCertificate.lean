import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorPayment

/-! Insert the real projection of the determinant anchor into the actual
ordinary request. The certificate survives arbitrary changes to the clocks
because it uses only the two frame parameters and the prescribed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianGammaRealValues (projection)
open GaussianRationalMetric (distanceBounded bounded)
open KappaLinkBound (kappaCap)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCenterName (source)
open RationalGaussianEmbedding (axis)
open RHContourAnchorPayment (padding)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t F U H : PTm 1)

theorem initialCertificate (s : Request) (hN : s.N = r.N) (hy : s.y = r.y)
    (hκ : s.κ = projection (r.initialAnchor W D c P t F U H one))
    (src : Γ ⊢[PRAAx] source modulus r.d)
    (ht : Γ ⊢[PRAAx] le (padding modulus r.d r.w.J) t) :
    Γ ⊢[PRAAx] axis s.κ ⋏ bounded s.κ (kappaCap modulus r.d r.w.J) one ⋏
      distanceBounded s.κ (s.initialAnchor W D c P t F U H one) one
        (unit (s.precision W D c P F U H one)) := by
  rw [hκ,r.sameAnchor W D c P t F U H one s hN hy,
    (r.sameSchedule W D c P t F U H one s hN hy).2.2]
  exact RHContourAnchorPayment.paid modulus r.d r.w.J t (r.precision W D c P F U H one) src ht

#print axioms initialCertificate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
