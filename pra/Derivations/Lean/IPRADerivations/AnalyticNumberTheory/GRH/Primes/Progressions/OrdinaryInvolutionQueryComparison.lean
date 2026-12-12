import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryShares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryApplied

/-! Certify all points of the right-hand mesh for the actual signed
polynomial. The only analytic conditions on the model coefficients
are that they lie on the real axis. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 3100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionVertexEndpoint (comparisons)
open RationalGaussianEmbedding (axis)
open RHContourMellinExplicitCompare (cost)
open RHContourQueryIntegralClocks (barrier)
open RHContourQueryReserve (reserve)
open RHContourQueryWeights (fits radius)
open RHContourRealShares (shares)
open RHContourRowBound (size constant big)

variable {Γ : List (Fm PTm 1)}

namespace OrdinaryInvolutionQueryRule.Request

theorem compare (r : Request)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N) (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hA : Γ ⊢[PRAAx] le (RHContourQueryModel.cost modulus r.d r.w.J) r.A)
    (hT : Γ ⊢[PRAAx] le (cost (size r.K) (size r.κ)) r.T)
    (hC : Γ ⊢[PRAAx] le (constant r.K r.κ) r.C)
    (he : Γ ⊢[PRAAx] le (reserve modulus r.b r.m) r.extra)
    (ht : Γ ⊢[PRAAx] le (barrier modulus r.b r.m) r.p)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ) :
    Γ ⊢[PRAAx] comparisons r.rule r.N r.y := by
  have geometry := r.rule.geometry r.N r.y hN
  have hE : Γ ⊢[PRAAx] le one r.w.E := geometry.andE₁
  have left : Γ ⊢[PRAAx] le r.w.C r.w.E := geometry.andE₂.andE₂.andE₁
  have hb := le_trans Common.one_le_two (RHContourQueryMesh.large r.w r.plan.B (r.height hN))
  have room : Γ ⊢[PRAAx] le (reserve modulus r.b r.m) r.clock := le_trans he (le_add_left _ _)
  have integrals := RHContourQueryApplied.parts modulus r.d r.b r.clock r.w.J r.p
    r.w.C r.w.E r.K r.κ r.m (size r.K) (size r.κ) hb hE left (big _) (big _) room ht
  exact r.from_parts (shares r.grid) (radius r.K r.κ r.l) r.payload _ hN hc hA hT
    (fits _ _ _ _ hC) (r.certified hN hK hκ).andE₂ integrals

end OrdinaryInvolutionQueryRule.Request

namespace OrdinaryInvolutionQueryChoice

theorem compare (N y K κ B e p : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hc : Γ ⊢[PRAAx] le (floor N y K κ) B)
    (ht : Γ ⊢[PRAAx] le (threshold N y K κ B) p)
    (hK : Γ ⊢[PRAAx] axis K) (hκ : Γ ⊢[PRAAx] axis κ) :
    Γ ⊢[PRAAx] comparisons (choice N y K κ B e p).rule N y := by
  let r := choice N y K κ B e p
  have cap : Γ ⊢[PRAAx] le r.floor r.B := by
    rw [floor_eq N y K κ B e p]
    exact hc
  have clock : Γ ⊢[PRAAx] le (barrier modulus r.b r.m) r.p := by
    rw [barrier_eq N y K κ B e p]
    exact ht
  exact r.compare hN cap (model N y K κ B e p) (le_refl _) (le_refl _)
    (funded N y K κ B e p) clock hK hκ

end OrdinaryInvolutionQueryChoice

#print axioms OrdinaryInvolutionQueryRule.Request.compare
#print axioms OrdinaryInvolutionQueryChoice.compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
