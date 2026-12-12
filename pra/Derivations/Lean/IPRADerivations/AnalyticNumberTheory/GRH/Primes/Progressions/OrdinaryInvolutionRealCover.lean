import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryShares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCover

/-! Transfer the real chain of disks to the same polynomial used in
the ordinary vertex comparisons. The end cap pays for the envelope,
while the static floor pays for all the complex sampling errors. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open RHContourEnvelope (covers)
open RHContourQueryWeights (radius fits)
open RHContourRealBound (path disks)
open RHContourRealClocks (clocks)
open RHContourRealPath (steps)
open RHContourRealShares (shares)
open RHContourRowBound (constant)
open RHContourShiftContinuation (degree)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

private theorem enlarge (J C E H P A B : PTm 1)
    (h : Γ ⊢[PRAAx] covers J C E H P A) (hle : Γ ⊢[PRAAx] le A B) :
    Γ ⊢[PRAAx] covers J C E H P B := by
  unfold covers at h ⊢
  ipra_enter [hz,low] with [hle]
  exact bounded_radius_mono _ _ _ _ _ (le_refl _) (le_refl _) (mul_le_mul_right one hle)
    ((h.allOpen.wk.wk.impE hz).impE low)

namespace Request

variable (r : Request)

theorem real_cover (h : Grid) (c : PTm 1) (G : PTm 3) (W D P A : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hC : Γ ⊢[PRAAx] le (constant r.K r.κ) r.C)
    (cap : Γ ⊢[PRAAx] le (two*(one+A)+one) r.B)
    (route : Γ ⊢[PRAAx] path h r.payload W r.w.C r.w.E D)
    (mesh : Γ ⊢[PRAAx] nodeDen r.grid x ≐ nodeDen h r.payload)
    (off : Γ ⊢[PRAAx] scalarAt r.grid.offset x ≐ scalarAt h.offset r.payload)
    (clock : Γ ⊢[PRAAx] r.p ≐ scalarAt h.kernelClock r.payload)
    (hl : Γ ⊢[PRAAx] le r.l P) (hp : Γ ⊢[PRAAx] le r.accuracy r.p) :
    let T := steps W r.w.C r.w.E D
    (Γ ⊢[PRAAx] clocks h c T P r.payload) →
    (Γ ⊢[PRAAx] disks h (shares r.grid) c G T P r.payload A) →
    (Γ ⊢[PRAAx] r.rule.covers r.N r.y) := by
  intro T budget germs
  let R := radius r.K r.κ r.l
  have paid := r.paid R hN hc (fits _ _ _ _ hC)
  have contour := RHContourRealCover.contour r.grid h (shares r.grid) c G r.w.J r.w.H x
    r.payload (degree r.w r.plan.B) r.l r.accuracy r.p r.w.C r.w.E r.K r.κ r.w.f R W D P A
    route mesh off clock hl hp budget (r.positive _ hK hκ) germs paid.andE₁
    (r.certified hN hK hκ).andE₁ paid.andE₂.andE₂.andE₁
  exact r.cover (enlarge _ _ _ _ _ _ _ contour cap)

end Request

#print axioms Request.real_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule
