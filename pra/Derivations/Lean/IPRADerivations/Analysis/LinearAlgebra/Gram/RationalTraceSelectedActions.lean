import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionReady
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionProgram

/-! # Compute both actions from the stored sections

The mixed scan stores two matrices. Each one determines both the
action on its side and the lift used for the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open MomentParameters (shared)
open RationalBlockMatrices (subst_vcatMat)
open RationalMatrixAlgebra (subst_matMul)
open RationalMetricGraph (Coordinates induced)
open RationalPositiveDefiniteInverse (subst_ratInv)

variable {n : ℕ}

def selectActions (z : MotionPair n) (d : TraceDiagram n) (L R h : PTm n) :=
  {d with
    U := (z.integralModel z.X h zero).sectionAction d.g z.u h L
    V := (z.integralModel z.Y h zero).sectionAction d.g z.u h R}

def selectedProgram (z : MotionPair 2) (d : TraceDiagram 2) (L R : PTm 2) :=
  z.sectionProgram (z.selectActions d L R (two*sndT (fstT shared))) L R

theorem read_section_action (z : FrameModel 2) (g m h V : PTm 2) (w u : PTm n) :
    inst2 (z.sectionAction g m h V) w u =
      (readFrame z w u).sectionAction (inst2 g w u) (inst2 m w u) (inst2 h w u) (inst2 V w u) := by
  simp [FrameModel.sectionAction,FrameModel.reversed,FrameModel.projected,
    Coordinates.exchangeWith,Coordinates.compose,readFrame,inst2,induced,
    subst_matMul,subst_ratInv,subst_vcatMat]

theorem read_selected (z : MotionPair 2) (d : TraceDiagram 2) (L R : PTm 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := (z.selectedProgram d L R).prepared c K
    let r := (p.output true c K).read w u
    let a := z.read w u
    let l := inst2 L w u
    let m := inst2 R w u
    let h := two*r.f
    let base := (d.prepared c K).read w u
    p.read w u = a.installSections (a.selectActions base l m h) l m h := by
  intro p r a l m h base
  unfold p selectedProgram
  rw [read_section_program]
  have dim : inst2 (two*sndT (fstT shared)) w u = h := by
    change inst2 (two*sndT (fstT shared)) w u = two*inst2 (sndT (fstT shared)) w u
    simp [inst2,two,one]
  simp only [prepared,crossWeights,storedOrder,withScale,selectActions,TraceDiagram.read,
    read_section_action,read_integral_model,dim]
  rfl

#print axioms read_section_action
#print axioms read_selected

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
