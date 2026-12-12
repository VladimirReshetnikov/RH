import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealClocks

/-! A single corrected germ for the real continuation. A local step
only asks for clearance at the two adjacent centres. In particular
no clearance at a later centre is assumed in the induction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (subst_horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ActualScheduleAssembly (initialDemand)
open ActualScheduleClock (degreeProgram)
open ChartRecentringGuard (constantCap capAt subst_capAt)
open FinitePolePilotChain (diskCap)
open GaussianRationalHorner (qadd qmul)
open OneBlockNodesStage (stageDemand stageK)
open PoleSumChart (polarApart)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RHContourCorrectionProgram (floor radius)
open RHContourRealClocks (extra)
open ScheduleGuardsHorizon (final_le_horizon)
open WideCapAssembly (wideGermInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (K rb f r R S μ Q d : PTm 1) (ctr : PTm 2) (g : Grid) (c : PTm 1)

def program := RHContourCorrectionProgram.program
  (RHContourRealModelGerms.program K rb f r R S μ ctr) Q d

def guards (T P x A B F M V A0 AR : PTm n) :=
  RHContourCorrectionModel.guards (inst1 K x) (inst1 f x) (inst1 r x)
    (inst1 R x) (inst1 S x) (inst1 μ x) F M V A0 AR B P ⋏
  (length (inst1 Q x) ≐ succ (inst1 d x)) ⋏
  diskCap (inst1 Q x) (T+num 128) one A one ⋏ le (floor A) P ⋏
  (radius B A ≐ capAt c x) ⋏
  (inst3 degreeProgram zero (initialDemand (constantCap c) (extra g c) T P x) x ≐ inst1 d x)

ipra_subst guards [subst_length,subst_capAt,initialDemand,subst_horizon]

theorem step (T P x A B F M V A0 AR t : PTm n)
    (fixed : Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR)
    (ht : Γ ⊢[PRAAx] lt t T)
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r x) (inst1 R x) (inst1 S x)
      (inst2 ctr t x) one F)
    (next : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r x) (inst1 R x) (inst1 S x)
      (inst2 ctr (succ t) x) one F)
    (shift : Γ ⊢[PRAAx] qadd (inst2 ctr t x) (qmul (inst1 μ x) LogDerivGermOverlap.half) ≐
      inst2 ctr (succ t) x) :
    Γ ⊢[PRAAx] wideGermInputs (program K rb f r R S μ Q d ctr) (constantCap c)
      (stageDemand g c) t (stageK g c T P t x) x := by
  unfold guards at fixed
  ipra_rcases fixed as ⟨model,hQ,outer,budget,size,degree⟩
  exact RHContourCorrectionSchedule.stage _ Q d c (extra g c) T P x A B t hQ outer
    budget size degree ht (RHContourCorrectionModel.step K rb f r R S μ ctr (constantCap c)
      (extra g c) x t _ P B F M V A0 AR (final_le_horizon _ _ _ _ _ _) model far next shift)

theorem last (T P x A B F M V A0 AR : PTm n)
    (fixed : Γ ⊢[PRAAx] guards K f r R S μ Q d g c T P x A B F M V A0 AR)
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r x) (inst1 R x) (inst1 S x)
      (inst2 ctr T x) one F) :
    let Z := inst3 (program K rb f r R S μ Q d ctr) T P x
    let e := inst3 degreeProgram T P x
    Γ ⊢[PRAAx] length Z ≐ succ e ⋏ canonicalCoefficients Z e (succ e) ⋏
      diskCap Z (num 4) one (radius B A) one := by
  unfold guards at fixed
  ipra_rcases fixed as ⟨model,hQ,outer,budget,_,degree⟩
  have terms := RHContourCorrectionModel.cap K rb f r R S μ ctr x T P _ _ _ _ _ _ model far
  exact RHContourCorrectionSchedule.last _ Q d c (extra g c) T P x A B hQ outer
    (by ipra_le! with [budget] using [floor]) degree terms.andE₁ terms.andE₂

#print axioms step
#print axioms last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionPath
