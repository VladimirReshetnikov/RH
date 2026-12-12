import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryExtension

/-! A single longer source for all real windows. Its exponent may
be chosen after the complex cutoff. The mesh, twist and log clock
stay fixed, and all the original complex rows retain their values. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourMellinSlacks (slacks)
open RHContourQuery (lift lifted)
open RHContourQueryWeights (radius allowance)
open GaussianRationalMetric (bounded)
open RHContourRowBound (big)
open RHContourRealShares (shares)
open RHContourShareExtension (extend)
open RHContourShortGrid (cutoff)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)} (r : Request) (L : PTm 1)

def longGrid := extend r.grid (lift (unit L)) (r.grid.source.mesh*pw two (two*(two*lift (unit L))))

theorem long_cutoff : Γ ⊢[PRAAx] scalarAt (r.longGrid L).source.cutoff x ≐ unit L := by
  have h := lifted (Γ := Γ) (unit L) (var 0 : PTm 1) zero zero
  rw [DecayGridConcrete.scalarAt_var] at h
  exact h

private theorem height_at (M X : PTm 1) :
    scalarAt (M*pw two (two*(two*X))) x = scalarAt M x*pw two (two*(two*scalarAt X x)) := by
  simp [scalarAt,pw]

theorem long_height : Γ ⊢[PRAAx] scalarAt (r.longGrid L).source.horizon x ≐
    scalarAt r.grid.source.mesh x*pw two (two*(two*unit L)) := by
  change Γ ⊢[PRAAx] scalarAt (r.grid.source.mesh*pw two (two*(two*lift (unit L)))) x ≐ _
  rw [height_at]
  exact congrMul (.eqRefl _) (congrAp2 powF (congrMul (.eqRefl _) (congrMul (.eqRefl _)
    (r.long_cutoff L))) (.eqRefl _))

theorem slacks_long_of_bounds (U V : PTm 1)
    (hU : Γ ⊢[PRAAx] bounded r.K U one) (hV : Γ ⊢[PRAAx] bounded r.κ V one)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ) (hl : Γ ⊢[PRAAx] le r.l L) :
    Γ ⊢[PRAAx] slacks r.grid (shares (r.longGrid L)) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      (allowance U V r.l) r.payload := by
  let T := cutoff modulus r.b (succ r.m)
  have bound : Γ ⊢[PRAAx] le T (unit L) :=
    le_congr (Common.pw_one (unit r.l)).eqSymm (.eqRefl _) (unit_monotone hl)
  have step : Γ ⊢[PRAAx] le (succ T) (pw two (two*(two*unit L))) :=
    le_trans (by ipra_le! with [bound]) (RationalClosure.succ_le_two_pow _)
  exact r.slacks_extended_of_bounds (r.longGrid L).source.cutoff (r.longGrid L).source.horizon U V
    hU hV hN hK hκ
    (le_congr (.eqRefl _) (r.long_cutoff L).eqSymm bound)
    (le_congr (.eqRefl _) (r.long_height L).eqSymm (mul_le_mul_left _ step))

theorem slacks_long (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ) (hl : Γ ⊢[PRAAx] le r.l L) :
    Γ ⊢[PRAAx] slacks r.grid (shares (r.longGrid L)) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      (radius r.K r.κ r.l) r.payload :=
  r.slacks_long_of_bounds L _ _ (big _) (big _) hN hK hκ hl

#print axioms slacks_long_of_bounds
#print axioms long_cutoff
#print axioms long_height
#print axioms slacks_long

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
