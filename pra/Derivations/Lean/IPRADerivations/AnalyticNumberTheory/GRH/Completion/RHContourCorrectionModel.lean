import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelSchedule

/-! A local regularized chart with one bit reserved for the finite
correction. The constants are fixed before the schedule starts.
Only the two adjacent centres require root clearance in a step. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ActualScheduleClock (degreeProgram demand)
open FinitePolePilotChain (diskCap)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open PoleSumChart (polarApart polarCap polarRadius)
open RHContourCorrectionProgram (strong)
open RHContourRealModelClock (paid_at floorAt bits)
open RHContourRealModelGerms (program program_at cap_at overlap)
open RHContourRealModelReference (anchor)
open ZeroFreeModelChart (zeroFreeBounds zero_free_chart_length)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def guards (K f r R S μ F M V A0 AR B P : PTm n) :=
  let g := reciprocal f
  le one F ⋏ le one V ⋏ le one M ⋏
    zeroFreeBounds K (anchor f r R S) R (reducedList (qnegative g) r R) S (reducedList g r S) M ⋏
    bounded μ one V ⋏ le (one*num 128*(two*F)) V ⋏
    le (num 3*F) A0 ⋏ le (polarCap R S F M) AR ⋏
    le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) B ⋏
    le (floorAt (polarRadius R S F M) A0 AR (num 3)) P

ipra_subst guards [floorAt,bits,polarRadius,polarCap,subst_length]

variable (K rb f r0 Ru Rt μ : PTm 1) (ctr : PTm 2)

theorem step (cap : PTm 2) (extra : PTm 3) (x t k P B F M V A0 AR : PTm n)
    (late : Γ ⊢[PRAAx] le P k)
    (fixed : Γ ⊢[PRAAx] guards (inst1 K x) (inst1 f x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst1 μ x) F M V A0 AR B P) :
    let r := inst1 r0 x
    let R := inst1 Ru x
    let S := inst1 Rt x
    let c := inst2 ctr t x
    let c' := inst2 ctr (succ t) x
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) r R S c one F) →
    (Γ ⊢[PRAAx] polarApart (inst1 rb x) r R S c' one F) →
    (Γ ⊢[PRAAx] qadd c (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐ c') →
    (Γ ⊢[PRAAx] strong (program K rb f r0 Ru Rt μ ctr) (demand cap extra) t k x B) := by
  intro r R S c c' far far' shift
  let e := succ (k+two)
  let Z := polarRadius R S F M
  simp only [guards] at fixed
  ipra_rcases fixed as ⟨hF,hV,hM,bounds,hμ,reach,hA0,hAR,hB,budget⟩
  have clocks := paid_at cap extra t k x Z A0 AR e (num 3) (by ipra_le! using [e]) (le_trans budget late)
  have reachJ : Γ ⊢[PRAAx] le (one*(num 128*F)) (V*num 8) := by ipra_le! with [reach]
  simp only [strong,program_at]
  refine .andI (zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (.andI (cap_at _ _ _ _ _ _ _ _ _ _ _ F M one V A0 AR B _ hF hV far bounds hμ
      reach hA0 hAR hB (by ipra_le!))
      (.andI (zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _) ?_))
  exact overlap _ _ _ _ _ _ _ _ c c' _ _ _ F M one V (num 128) A0 AR (bits Z A0 AR) e
    hF hV hM (by ipra_le!) far far' bounds hμ shift reach reachJ hA0 hAR
    clocks.andE₁ clocks.andE₂.andE₁ clocks.andE₂.andE₂.andE₁ clocks.andE₂.andE₂.andE₂

theorem cap (x t P B F M V A0 AR : PTm n)
    (fixed : Γ ⊢[PRAAx] guards (inst1 K x) (inst1 f x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst1 μ x) F M V A0 AR B P)
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr t x) one F) :
    let C := inst3 (program K rb f r0 Ru Rt μ ctr) t P x
    Γ ⊢[PRAAx] length C ≐ succ (inst3 degreeProgram t P x) ⋏ diskCap C (num 4) one B one := by
  simp only [guards] at fixed
  ipra_rcases fixed as ⟨hF,hV,_,bounds,hμ,reach,hA0,hAR,hB,_⟩
  simp only [program_at]
  exact .andI (zero_free_chart_length _ _ _ _ _ _ _ _ _ _ _)
    (cap_at _ _ _ _ _ _ _ _ _ _ _ F M one V A0 AR B _ hF hV far bounds hμ
      reach hA0 hAR hB (by ipra_le!))

#print axioms step
#print axioms cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionModel
