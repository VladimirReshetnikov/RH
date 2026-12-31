import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLabels
import IPRADerivations.Foundations.GeneratedModels.FirstCoverFamily

/-! # Varying the moving order and the rank across a list of stages

For each stage the numerical and level conditions imply a bound on
every prefix, independent of the support bounds of its points. The
principal level need only exist at each stage. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (TransportLevel activeRow)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalLiftKernel.Program (classes)

def FamilyBounds (M : PRAModel) (x : M.V) (F : TransportLevel) (d X U c N y : PTm 1) :=
  ∀ t, lt t N ∈ theory M x →
    let z := pairT t y
    ∃ K, labelBounds F (inst1 d z) (inst1 X z) (inst1 U z) K (inst1 c z) ∈ theory M x

theorem classes_at (X z : PTm 1) : inst1 (classes X) z = classes (inst1 X z) := by
  simp only [inst1,classes,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero,PTm.subst_num]

variable {M : PRAModel} {x : M.V} {F : TransportLevel} {d X U c N y : PTm 1}

theorem FamilyBounds.labels (h : FamilyBounds M x F d X U c N y) (L V : PTm 2) :
    FirstCover.LabeledFamily M x (movingRelation F L V d X U c) N y (classes X)
      (fun t => activeRow M x (movingMask L V d X U) (pairT t y)) := by
  intro t ht i
  obtain ⟨K,bounds⟩ := h t ht
  rw [classes_at]
  exact moving_labels L V bounds i

#print axioms classes_at
#print axioms FamilyBounds.labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
