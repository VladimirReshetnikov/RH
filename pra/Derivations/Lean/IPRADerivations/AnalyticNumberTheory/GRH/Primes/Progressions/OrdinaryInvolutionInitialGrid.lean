import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLongGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialFunding

/-! The common long source evaluates the determinant names at the
rounded mesh. Its optional refinement pays both the comparison on
the original clock and the separate observation at the new vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourInitialDeterminant (clocks)
open RHContourInitialFunding (reserve)
open RHContourInitialTails (denominator threshold)
open RHContourInitialTransfer (source)
open RHContourQuery (fixed lift lifted)
open RHContourShortGrid (read)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

private theorem value (F : PTm 1) : Γ ⊢[PRAAx] scalarAt (lift F) x ≐ F := by
  have h := lifted (Γ := Γ) F (var 0 : PTm 1) zero zero
  rw [scalarAt_var] at h
  exact h

private theorem grid_read (q d b m e : PTm 1) :
    let g := fixed q d b m e
    let v := scalarAt g.gridClock x
    let p := scalarAt g.logClock x
    Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh p ⋏
      le e v ⋏ le (num 3*v) p := by
  intro g v p
  have observed := read (Γ := Γ) (lift q) (lift d) (lift b) (lift m) (lift e) x
  ipra_rcases observed as ⟨_,gridEq,logEq,_,meshEq,_⟩
  have reserve := RHContourShortGrid.reserve (Γ := Γ) (scalarAt (lift q) x) (scalarAt (lift d) x)
    (scalarAt (lift b) x) (scalarAt (lift m) x) (scalarAt (lift e) x)
  exact .andI (meshEq.eqTrans (congrMul (.eqRefl _) (congrAp2 powF logEq.eqSymm (.eqRefl _))))
    (.andI (le_congr (value e) gridEq.eqSymm reserve.andE₁)
      (le_congr (congrMul (.eqRefl _) gridEq.eqSymm) logEq.eqSymm reserve.andE₂))

variable (r : Request) (k L m A : PTm 1)

theorem long_read :
    let g := r.longGrid L
    let v := scalarAt g.gridClock x
    let p := scalarAt g.logClock x
    Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ r.d ⋏ scalarAt g.source.modulus x ≐ modulus ⋏
      scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh p ⋏
      le r.extra v ⋏ le (num 3*v) p := by
  intro g v p
  ipra_rcases grid_read (Γ := Γ) modulus r.d r.b (succ r.m) r.clock as ⟨eq,hv,hp⟩
  exact .andI (value r.d) (.andI (value modulus) (.andI eq
    (.andI (le_trans (le_add_left _ _) hv) hp)))

theorem initialSource (lower : Γ ⊢[PRAAx] le (succ k) L)
    (he : Γ ⊢[PRAAx] le (RHContourInitialTransfer.extra k L m) r.extra) :
    Γ ⊢[PRAAx] source (r.longGrid L) k x L m := by
  let g := r.longGrid L
  have cut := r.long_cutoff (Γ := Γ) L
  ipra_rcases r.long_read (Γ := Γ) L as ⟨_,_,eq,hv,hp⟩
  have step : Γ ⊢[PRAAx] le (succ (unit k)) (unit (succ k)) := by
    have hu : Γ ⊢[PRAAx] le one (pw two k) := unit_positive k
    unfold unit
    ipra_rw [pw_succ two k]
    ipra_le! with [hu]
  have height : Γ ⊢[PRAAx] scalarAt g.source.horizon x ≐
      scalarAt g.source.mesh x*pw two (two*(two*scalarAt g.source.cutoff x)) :=
    (r.long_height L).eqTrans (congrMul (.eqRefl _)
      (congrAp2 powF (congrMul (.eqRefl _) (congrMul (.eqRefl _) cut.eqSymm)) (.eqRefl _)))
  refine .andI ?_ (.andI (le_congr (.eqRefl _) cut.eqSymm (le_trans step (unit_monotone lower)))
    (.andI (le_congr cut.eqSymm (.eqRefl _) (le_refl _))
      (.andI eq (.andI (le_congr (.eqRefl _) height.eqSymm (le_refl _))
        (le_trans (add_le_add_left _ (le_trans he hv)) (le_trans ?_ hp))))))
  · change Γ ⊢[PRAAx] scalarAt zero x ≐ zero
    simp only [scalarAt,PTm.subst_zero]
    exact .eqRefl _
  · ipra_le!

def initialClock := RHContourInitialModel.clock modulus r.d (denominator k L m A) k L (succ m)
  (scalarAt r.grid.gridClock x)

theorem initialClocks (lower : Γ ⊢[PRAAx] le (succ k) L) (upper : Γ ⊢[PRAAx] le L (k+succ k))
    (large : Γ ⊢[PRAAx] le (threshold modulus (RHContourInitialTails.accuracy m A)) k)
    (he : Γ ⊢[PRAAx] le (reserve modulus k L m A) r.extra) :
    Γ ⊢[PRAAx] clocks (r.longGrid L) (lift (r.initialClock k L m A)) modulus r.d k x L m
      (denominator k L m A) := by
  ipra_rcases r.long_read (Γ := Γ) L as ⟨_,_,_,hv,hp⟩
  exact RHContourInitialFunding.paid _ _ _ _ _ _ _ _ _ lower upper large
    (r.long_cutoff L) (le_trans he hv) (le_trans (by ipra_le!) hp) (value _)

#print axioms long_read
#print axioms initialSource
#print axioms initialClocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
