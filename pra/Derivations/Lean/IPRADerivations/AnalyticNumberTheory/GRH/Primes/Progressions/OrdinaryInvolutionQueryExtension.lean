import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryShares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShareExtension

/-! The absolute values from a longer arithmetic source can be used
throughout the real path. The short complex query has already paid
its own cutoff, factorial horizon and Euler mesh conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourMellinSlacks (slacks)
open RHContourQuery (fixed lift lifted)
open RHContourQueryWeights (radius allowance)
open GaussianRationalMetric (bounded)
open RHContourRowBound (big)
open RHContourRealShares (shares)
open RHContourShareExtension (extend ready)
open RHContourShortGrid (cutoff clock_paid read)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

theorem fixed_ready (q d b m e X H : PTm 1) :
    let g := fixed q d b m e
    let T := cutoff q b m
    (Γ ⊢[PRAAx] le T (scalarAt X x)) →
    (Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*succ T) (scalarAt H x)) →
    (Γ ⊢[PRAAx] ready g X H x T) := by
  intro g T hX hH
  have cut : g.source.cutoff = lift T := by
    simp [g,T,fixed,RHContourShortGrid.grid,RHContourShortGrid.source,lift,scalarAt]
  have tc : Γ ⊢[PRAAx] scalarAt g.source.cutoff x ≐ T := by
    rw [cut]
    have h := lifted (Γ := Γ) T (var 0 : PTm 1) zero zero
    rw [DecayGridConcrete.scalarAt_var] at h
    exact h
  have observed := read (Γ := Γ) (lift q) (lift d) (lift b) (lift m) (lift e) x
  ipra_rcases observed as ⟨offset,v,p,c,mesh,hor⟩
  have matchT := tc.eqSymm.eqTrans c
  have positive := le_congr (.eqRefl _) matchT.eqSymm (unit_positive _)
  have clocks := le_congr v.eqSymm p.eqSymm (le_trans (le_add_right _ _) (clock_paid _ _ _ _ _))
  have hm : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (scalarAt g.logClock x) :=
    mesh.eqTrans (congrMul (.eqRefl _) (congrAp2 powF p.eqSymm (.eqRefl _)))
  have step : Γ ⊢[PRAAx] le (succ T) (pw two (two*(two*T))) :=
    le_trans (by ipra_le!) (RationalClosure.succ_le_two_pow _)
  refine .andI positive (.andI offset (.andI clocks (.andI hm
    (.andI (le_congr (.eqRefl _) tc.eqSymm (le_refl _)) (.andI hX (.andI ?_ hH))))))
  exact le_trans (mul_le_mul_left _ step)
    (le_congr (congrMul mesh (congrAp2 powF (congrMul (.eqRefl two)
      (congrMul (.eqRefl two) matchT)) (.eqRefl two))).eqSymm hor.eqSymm (le_refl _))

theorem slacks_extended_of_bounds (r : Request) (X H U V : PTm 1)
    (hU : Γ ⊢[PRAAx] bounded r.K U one) (hV : Γ ⊢[PRAAx] bounded r.κ V one)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hX : Γ ⊢[PRAAx] le (cutoff modulus r.b (succ r.m)) (scalarAt X x))
    (hH : Γ ⊢[PRAAx] le (scalarAt r.grid.source.mesh x*succ (cutoff modulus r.b (succ r.m))) (scalarAt H x)) :
    Γ ⊢[PRAAx] slacks r.grid (shares (extend r.grid X H)) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      (allowance U V r.l) r.payload :=
  RHContourShareExtension.slacks_extended r.grid X H x _ _ _ _ _ _ _ _
    (fixed_ready modulus r.d r.b (succ r.m) r.clock X H hX hH) (r.certified_of_bounds U V hU hV hN hK hκ).andE₁

theorem slacks_extended (r : Request) (X H : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hK : Γ ⊢[PRAAx] axis r.K) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hX : Γ ⊢[PRAAx] le (cutoff modulus r.b (succ r.m)) (scalarAt X x))
    (hH : Γ ⊢[PRAAx] le (scalarAt r.grid.source.mesh x*succ (cutoff modulus r.b (succ r.m))) (scalarAt H x)) :
    Γ ⊢[PRAAx] slacks r.grid (shares (extend r.grid X H)) r.count x r.p r.w.C r.w.E r.K r.κ r.w.f
      (radius r.K r.κ r.l) r.payload :=
  r.slacks_extended_of_bounds X H _ _ (big _) (big _) hN hK hκ hX hH

#print axioms fixed_ready
#print axioms slacks_extended

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
