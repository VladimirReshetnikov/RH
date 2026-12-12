import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealReport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisObservation

/-! The selected twisted report bounds the logarithmic derivative
on the part of the real path at or to the left of one. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealTwistedCap

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (twistedRoots)
open RHContourRealAxisObservation (twistedCap)
open RHContourRealCentre (centres denominator point_at)
open RHContourRealPath (steps subst_steps)
open RHContourRealReportBand (abscissa report at_node limit subst_report)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst limit [GeneratedExponentTables.subst_count,RetainedTaylorUniformDerivativeBound.subst_derivativeCap]

private theorem read_twisted (q d J k : PTm 1) (x : PTm n) :
    inst1 (twistedRoots q d J k) x =
      twistedRoots (inst1 q x) (inst1 d x) (inst1 J x) (inst1 k x) := by
  simp [inst1,SegmentPositivityTwisted.subst_twistedRoots]

theorem of_report (q d J k W E H : PTm 1) (x Q L H₀ B₀ ks C : PTm n) :
    let w := inst1 W x
    let e := inst1 E x
    let h := inst1 H x
    (Γ ⊢[PRAAx] report (inst1 q x) (inst1 d x) Q (inst1 J x) L H₀ B₀ ks (inst1 k x)) →
    (Γ ⊢[PRAAx] le one w) → (Γ ⊢[PRAAx] le one e) → (Γ ⊢[PRAAx] le one h) →
    (Γ ⊢[PRAAx] le C e) →
    (Γ ⊢[PRAAx] le ((num 8*L+one)*(two*e)) ((num 16*L)*(two*C+one))) →
    (Γ ⊢[PRAAx] twistedCap (twistedRoots q d J k) (centres J W E H) W E H (steps w C e h) x
      (limit (inst1 q x) Q (inst1 J x) B₀)) := by
  intro w e h src hW hE hH hC cut
  unfold twistedCap
  ipra_enter [hi,left] with [src,hW,hE,hH,hC,cut] using [w,e,h,subst_steps,subst_report,subst_limit]
  ipra_scope i sh Δ shifting [x,Q,L,H₀,B₀,ks,C]
  simp only [point_at,read_twisted]
  exact (at_node (inst1 q x') (inst1 d x') Q' (inst1 J x') L' H₀' B₀' ks' (inst1 k x')
    (inst1 W x') C' (inst1 E x') (inst1 H x') i src hW hE hH hC cut (le_of_lt hi)
    (le_trans left (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)))).andE₂

#print axioms of_report

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealTwistedCap

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open OrdinaryInvolutionLogEulerRows (modulus)
open RHContourRealAxisObservation (twistedCap)
open RHContourRealCentre (centres)

theorem twisted_cap {Γ : List (Fm PTm 1)} (r : Request) (W H t m : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (late : Γ ⊢[PRAAx] le r.frame.r.split t)
    (hW : Γ ⊢[PRAAx] le one W) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] twistedCap (r.realTwisted t m) (centres r.w.J W r.w.E H)
      W r.w.E H (r.duration W H) (var 0) r.frame.r.cap := by
  let u := r.frame.r
  have geometry := r.reportGeometry hN
  ipra_rcases geometry as ⟨hE,hC,_,cut⟩
  have cap := RHContourRealTwistedCap.of_report (Γ := Γ) modulus r.d r.w.J (r.realStage t m)
    W r.w.E H (var 0) u.Q u.L u.H u.C u.ks r.w.C
  simp only [readDatum] at cap
  exact cap (r.realReport t m hN late) hW hE hH (le_of_lt hC) cut

#print axioms twisted_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
