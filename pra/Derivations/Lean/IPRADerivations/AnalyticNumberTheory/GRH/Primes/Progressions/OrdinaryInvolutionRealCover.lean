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
open GaussianPositiveRealArithmetic (positiveTerms)
open RHContourMellinSlacks (slacks)
open RHContourEnvelope (covers)
open RHContourQueryWeights (radius fits)
open RHContourRealBound (path disks)
open RHContourRealClocks (clocks largest)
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

theorem cover_of_rows_at (R : PTm 1) (h : Grid) (μ : PTm 2) (z : PTm 1) (c : PTm 1) (G : PTm 3) (W D P A : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hR : Γ ⊢[PRAAx] le R (RHContourShortCosts.weight r.C r.l))
    (cap : Γ ⊢[PRAAx] le (two*(one+A)+one) r.B)
    (route : Γ ⊢[PRAAx] path h z W r.w.C r.w.E D)
    (mesh : Γ ⊢[PRAAx] nodeDen r.grid x ≐ nodeDen h z)
    (off : Γ ⊢[PRAAx] scalarAt r.grid.offset x ≐ scalarAt h.offset z)
    (clock : Γ ⊢[PRAAx] r.p ≐ scalarAt h.kernelClock z)
    (hl : Γ ⊢[PRAAx] le r.l P) (hp : Γ ⊢[PRAAx] le r.accuracy r.p) :
    let T := steps W r.w.C r.w.E D
    (Γ ⊢[PRAAx] clocks h c T P z) →
    (Γ ⊢[PRAAx] positiveTerms μ (largest h c T P z) z) →
    (Γ ⊢[PRAAx] slacks r.grid μ r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      R z) →
    (Γ ⊢[PRAAx] disks h μ c G T P z A) →
    (Γ ⊢[PRAAx] r.rule.covers r.N r.y) := by
  intro T budget pos rows germs
  have paid := r.paid R hN hc hR
  have contour := RHContourRealCover.contour r.grid h μ c G r.w.J r.w.H x
    z (degree r.w r.plan.B) r.l r.accuracy r.p r.w.C r.w.E r.K r.κ r.w.f R W D P A
    route mesh off clock hl hp budget pos germs paid.andE₁ rows paid.andE₂.andE₂.andE₁
  exact r.cover (enlarge _ _ _ _ _ _ _ contour cap)

theorem cover_of_rows (h : Grid) (μ : PTm 2) (z : PTm 1) (c : PTm 1) (G : PTm 3) (W D P A : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hC : Γ ⊢[PRAAx] le (constant r.K r.κ) r.C)
    (cap : Γ ⊢[PRAAx] le (two*(one+A)+one) r.B)
    (route : Γ ⊢[PRAAx] path h z W r.w.C r.w.E D)
    (mesh : Γ ⊢[PRAAx] nodeDen r.grid x ≐ nodeDen h z)
    (off : Γ ⊢[PRAAx] scalarAt r.grid.offset x ≐ scalarAt h.offset z)
    (clock : Γ ⊢[PRAAx] r.p ≐ scalarAt h.kernelClock z)
    (hl : Γ ⊢[PRAAx] le r.l P) (hp : Γ ⊢[PRAAx] le r.accuracy r.p) :
    let T := steps W r.w.C r.w.E D
    (Γ ⊢[PRAAx] clocks h c T P z) →
    (Γ ⊢[PRAAx] positiveTerms μ (largest h c T P z) z) →
    (Γ ⊢[PRAAx] slacks r.grid μ r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      (radius r.K r.κ r.l) z) →
    (Γ ⊢[PRAAx] disks h μ c G T P z A) →
    (Γ ⊢[PRAAx] r.rule.covers r.N r.y) :=
  r.cover_of_rows_at _ h μ z c G W D P A hN hc (fits _ _ _ _ hC) cap route mesh off clock hl hp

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
  exact r.cover_of_rows h (shares r.grid) r.payload c G W D P A hN hc hC cap
    route mesh off clock hl hp budget (r.positive _ hK hκ) (r.certified hN hK hκ).andE₁ germs

end Request

#print axioms Request.cover_of_rows
#print axioms Request.real_cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule
