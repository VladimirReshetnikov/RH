import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryWeights

/-! The vertex comparison and the real cover use the same absolute
values of the signed weights. Positivity holds for any real window
length, including windows larger than the complex sample. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positiveTerms)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourMellinDomination (weights)
open RHContourMellinSlacks (slacks)
open RHContourMellinWindow (data)
open RHContourQueryWeights (radius allowance)
open RHContourRowBound (big)
open GaussianRationalMetric (bounded)
open RHContourRealShares (shares signs natural_factor)
open RationalGaussianEmbedding (axis)

namespace Request

variable {Γ : List (Fm PTm 1)} (r : Request)

def payload := data x r.p r.w.C r.w.E r.K r.κ r.w.f

theorem certified_of_bounds (U H : PTm 1)
    (hU : Γ ⊢[PRAAx] bounded r.K U one) (hH : Γ ⊢[PRAAx] bounded r.κ H one)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ) :
    let R := allowance U H r.l
    Γ ⊢[PRAAx] slacks r.grid (shares r.grid) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f R r.payload ⋏
      weights r.grid (shares r.grid) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f R r.payload := by
  have hE : Γ ⊢[PRAAx] le one r.w.E := (r.rule.geometry r.N r.y hN).andE₁
  have h := RHContourQueryWeights.certified_of_bounds modulus r.d r.b (succ r.m) r.clock (var 0)
    r.p r.w.C r.w.E r.K r.κ (GeneratedExponentTables.count modulus) U H hU hH hE hK hκ
  simp only [DecayGridConcrete.scalarAt_var] at h
  exact h

theorem certified (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ) :
    let R := radius r.K r.κ r.l
    Γ ⊢[PRAAx] slacks r.grid (shares r.grid) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f R r.payload ⋏
      weights r.grid (shares r.grid) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f R r.payload :=
  r.certified_of_bounds _ _ (big _) (big _) hN hK hκ

theorem positive (N : PTm 1) (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ) :
    Γ ⊢[PRAAx] positiveTerms (shares r.grid) N r.payload :=
  signs r.grid N x r.p r.w.C r.w.E r.K r.κ r.w.f hK hκ (natural_factor (GeneratedExponentTables.count modulus))

end Request

#print axioms Request.certified_of_bounds
#print axioms Request.certified
#print axioms Request.positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule
