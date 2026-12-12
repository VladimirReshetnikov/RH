import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelClock

/-! Fund the regularized germ throughout the backward demand
schedule, given the clear centers and one cap at each stage. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open ActualScheduleAssembly (onSchedule)
open ActualScheduleClock (degreeProgram demand)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open PoleSumChart (polarApart polarRadius polarCap)
open RHContourRealModelClock (paid floor bits)
open RHContourRealModelGerms (program step)
open RHContourRealModelReference (anchor)
open ScheduleGuardsHorizon (final_le_horizon)
open WideCapAssembly (wideGermInputs)
open ZeroFreeModelChart (zeroFreeBounds)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst RHContourRealModelClock.bits [GaussianRootSchedule.subst_binaryLength]
ipra_subst RHContourRealModelClock.floor [subst_bits]

theorem step_paid (K rb f r0 Ru Rt μ : PTm 1) (ctr cap : PTm 2) (extra : PTm 3)
    (F M U V A0 AR t k x : PTm n) :
    let r := inst1 r0 x
    let R := inst1 Ru x
    let S := inst1 Rt x
    let g := reciprocal (inst1 f x)
    let c := inst2 ctr t x
    let c' := inst2 ctr (succ t) x
    (Γ ⊢[PRAAx] le one F) →
    (Γ ⊢[PRAAx] le one V) →
    (Γ ⊢[PRAAx] le one M) →
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) r R S c one F) →
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) r R S c' one F) →
    (Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x) (anchor (inst1 f x) r R S) R
      (reducedList (qnegative g) r R) S (reducedList g r S) M) →
    (Γ ⊢[PRAAx] bounded (inst1 μ x) U V) →
    (Γ ⊢[PRAAx] qadd c (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐ c') →
    (Γ ⊢[PRAAx] le (U*num 128*(two*F)) V) →
    (Γ ⊢[PRAAx] le (num 3*F) A0) →
    (Γ ⊢[PRAAx] le (polarCap R S F M) AR) →
    (Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) (inst2 cap t x)) →
    (Γ ⊢[PRAAx] le (floor (polarRadius R S F M) A0 AR) k) →
    (Γ ⊢[PRAAx] wideGermInputs (program K rb f r0 Ru Rt μ ctr) cap (demand cap extra) t k x) := by
  intro r R S g c c' hF hV hM far far' bounds hμ move reach hA0 hAR hcap budget
  have clocks := paid cap extra t k x (polarRadius R S F M) A0 AR budget
  have reachJ : Γ ⊢[PRAAx] le (U*(num 128*F)) (V*num 8) := by ipra_le! with [reach]
  exact step K rb f r0 Ru Rt μ ctr cap (demand cap extra) F M U V (num 128) A0 AR
    (bits (polarRadius R S F M) A0 AR) t k x hF hV hM (by ipra_le!) far far' bounds hμ move
    reach reachJ hA0 hAR hcap clocks.andE₁ clocks.andE₂.andE₁ clocks.andE₂.andE₂.andE₁
    clocks.andE₂.andE₂.andE₂

/-- One final demand funds the model at every earlier transition. -/
theorem scheduled (K rb f r0 Ru Rt μ : PTm 1) (ctr cap : PTm 2) (extra : PTm 3)
    (F M U V A0 AR T P x : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V) (hM : Γ ⊢[PRAAx] le one M)
    (bounds : Γ ⊢[PRAAx] zeroFreeBounds (inst1 K x)
      (anchor (inst1 f x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x))
      (inst1 Ru x) (reducedList (qnegative (reciprocal (inst1 f x))) (inst1 r0 x) (inst1 Ru x))
      (inst1 Rt x) (reducedList (reciprocal (inst1 f x)) (inst1 r0 x) (inst1 Rt x)) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 128*(two*F)) V)
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap (inst1 Ru x) (inst1 Rt x) F M) AR)
    (budget : Γ ⊢[PRAAx] le (floor (polarRadius (inst1 Ru x) (inst1 Rt x) F M) A0 AR) P)
    (geometry : Γ ⊢[PRAAx] onSchedule T
      (polarApart (inst1 rb (Syn.shift x)) (inst1 r0 (Syn.shift x))
        (inst1 Ru (Syn.shift x)) (inst1 Rt (Syn.shift x)) (inst2 ctr (var 0) (Syn.shift x)) one (Syn.shift F) ⋏
       polarApart (inst1 rb (Syn.shift x)) (inst1 r0 (Syn.shift x))
        (inst1 Ru (Syn.shift x)) (inst1 Rt (Syn.shift x)) (inst2 ctr (succ (var 0)) (Syn.shift x)) one
        (Syn.shift F) ⋏
       (qadd (inst2 ctr (var 0) (Syn.shift x))
         (qmul (inst1 μ (Syn.shift x)) LogDerivGermOverlap.half) ≐
          inst2 ctr (succ (var 0)) (Syn.shift x)) ⋏
       le ((Syn.shift M*(num 3*Syn.shift F)+Syn.shift M*(num 3*Syn.shift F))+
          two*(Syn.shift A0*Syn.shift AR)) (inst2 cap (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs (program K rb f r0 Ru Rt μ ctr) cap (demand cap extra) (var 0)
        (horizon (demand cap extra) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) := by
  unfold onSchedule
  ipra_enter [ht] with [hF,hV,hM,bounds,hμ,reach,hA0,hAR,budget] using [subst_floor,subst_length]
  ipra_scope t sh Δ shifting [F,M,U,V,A0,AR,T,P,x]
  have guards := geometry.allOpen.wk.impE ht
  exact step_paid K rb f r0 Ru Rt μ ctr cap extra F' M' U' V' A0' AR' t _ x'
    hF hV hM guards.andE₁ guards.andE₂.andE₁ bounds hμ
    guards.andE₂.andE₂.andE₁ reach hA0 hAR guards.andE₂.andE₂.andE₂
    (le_trans budget (final_le_horizon cap extra T' P' (succ t) x'))

#print axioms step_paid
#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelSchedule
