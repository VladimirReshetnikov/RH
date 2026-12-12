import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleOnSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepInduction

/-! Advance a backward-scheduled observation together with the
determinant margins through its current real chart. A local step may
use both invariants before establishing the next two. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealJointInduction

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedFormulas (BF)
open LeanProofs.IPRA.Foundations.BackwardDemand
  (horizon subst_horizon observation observationBit subst_observationBit
    bit_of_observation observation_of_bit observation_demand_congr horizon_step horizon_final)
open MarginStepInduction (marginAt allBelow violation all_below_of_sum violation_of_margin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def step (O : BF) (F μ δ : PTm 2) (D : PR 3) (N K x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    observation O (var 0)
      (ap3 D (var 0) (horizon D (Syn.shift N) (Syn.shift K) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
      (Syn.shift x) ⟶
    allBelow F μ δ (var 0) (Syn.shift x) ⟶
    observation O (succ (var 0)) (horizon D (Syn.shift N) (Syn.shift K) (succ (var 0)) (Syn.shift x))
      (Syn.shift x) ⋏ marginAt F μ δ (succ (var 0)) (Syn.shift x))

/-- The prefix of paid margins and the current observation are
simultaneous invariants of the finite continuation. -/
theorem transfer (O : BF) (F μ δ : PTm 2) (D : PR 3) (N K x : PTm n)
    (hbase : Γ ⊢[PRAAx] observation O zero (horizon D N K zero x) x)
    (hmargin : Γ ⊢[PRAAx] marginAt F μ δ zero x)
    (hstep : Γ ⊢[PRAAx] step O F μ δ D N K x) :
    Γ ⊢[PRAAx] observation O N K x ⋏ allBelow F μ δ N x := by
  have invariant : Γ ⊢[PRAAx]
      (observationBit O N (horizon D N K N x) x ≐ one) ⋏
      (ap2 (sumF (violation F μ δ)) (succ N) x ≐ zero) := by
    ipra_qfind_upto N with
      ((observationBit O (var 0) (horizon D (Syn.shift N) (Syn.shift K) (var 0) (Syn.shift x))
          (Syn.shift x) ≐ one) ⋏
        (ap2 (sumF (violation F μ δ)) (succ (var 0)) (Syn.shift x) ≐ zero))
      [subst_horizon,subst_observationBit,subst_ap2]
    · exact .andI (bit_of_observation O _ _ _ hbase)
        ((sum_singleton _ x).eqTrans (violation_of_margin _ _ _ _ _ hmargin))
    · ipra_step [ih,range]
      let t : PTm (n+1) := var 0
      let Y := Syn.shift x
      let q := horizon D (Syn.shift N) (Syn.shift K) (succ t) Y
      have obs := observation_demand_congr O t Y (horizon_step D _ _ _ _ range)
        (observation_of_bit O _ _ _ ih.andE₁)
      have priorMargins := all_below_of_sum F μ δ t Y ih.andE₂
      have next := (((hstep.allOpen.wk.wk.impE range).impE obs).impE priorMargins)
      refine .andI (bit_of_observation O (succ t) q Y next.andE₁) ?_
      have nextZero := violation_of_margin F μ δ (succ t) Y next.andE₂
      ipra_rw [sum_succ',ih.andE₂,nextZero]
      ipra_ring
  exact .andI
    (observation_demand_congr O N x (horizon_final D N K x)
      (observation_of_bit O _ _ _ invariant.andE₁))
    (all_below_of_sum F μ δ N x invariant.andE₂)

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealJointInduction
