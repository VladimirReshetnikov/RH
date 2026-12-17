import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionMixed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphProgram

/-! # Read a mixed scan with two stored sections

Each section can be computed by its own two-variable program.
The row substitution uses the same row address as the cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalBlockMatrices (subst_hcatMat subst_vcatMat)
open RationalBlockTriangular (subst_zeroMat subst_matNeg)
open RationalGraphKernel (first second pad)
open RationalIntegralPlane (generatorRows subst_standardColumns)
open RationalIntegralProjection (paddedMap subst_rank subst_map)
open RationalMatrixAlgebra (subst_matMul subst_identityMat)
open RationalMetricGraph (Coordinates)
open RationalPositiveDefiniteInverse (subst_ratInv)
open MomentParameters (shared)

variable {n : ℕ}

theorem read_section_lift (l : TraceLift 2) (z : FrameModel 2) (T g X m h : PTm 2) (w u : PTm n) :
    (onSection l z T g X m h).read w u = onSection (l.read w u) (readFrame z w u)
      (inst2 T w u) (inst2 g w u) (inst2 X w u) (inst2 m w u) (inst2 h w u) := by
  simp [onSection,TraceLift.graph,TraceLift.read,readFrame,FrameModel.constraints,
    FrameModel.projected,Coordinates.system,
    Coordinates.exchangeWith,Coordinates.compose,inst2,one,two,subst_vcatMat,
    subst_matMul,subst_ratInv,first,second,pad,subst_hcatMat,
    subst_identityMat,subst_zeroMat,subst_matNeg,TraceProgram.generatorMap,generatorRows,
    RationalIntegralPlane.jointProjection,
    paddedMap,subst_rank,subst_map,subst_standardColumns]

namespace MotionPair

theorem read_install_sections (z : MotionPair 2) (d : TraceDiagram 2) (A B h : PTm 2) (w u : PTm n) :
    (z.installSections d A B h).read w u = (z.read w u).installSections (d.read w u)
      (inst2 A w u) (inst2 B w u) (inst2 h w u) := by
  simp only [installSections,TraceDiagram.read,read_section_lift,read_integral_model]
  rfl

def sectionProgram (z : MotionPair 2) (d : TraceDiagram 2) (A B : PTm 2) :=
  z.installSections d.storedOrder A B (two*sndT (fstT shared))

theorem prepare_sections (z : MotionPair 2) (d : TraceDiagram 2) (A B : PTm 2) (c : Cut 2) (K : PTm 2) :
    (z.sectionProgram d A B).prepared c K =
      z.installSections (d.prepared c K) A B (two*sndT (fstT shared)) := by
  simp only [sectionProgram,installSections,prepared,crossWeights,storedOrder,withScale,
    onSection,TraceLift.graph]

theorem read_section_program (z : MotionPair 2) (mix : Bool) (d : TraceDiagram 2) (A B : PTm 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := (z.sectionProgram d A B).prepared c K
    let r := (p.output mix c K).read w u
    p.read w u = (z.read w u).installSections ((d.prepared c K).read w u)
      (inst2 A w u) (inst2 B w u) (two*r.f) := by
  intro p r
  unfold p
  rw [prepare_sections,read_install_sections]
  apply congrArg ((z.read w u).installSections ((d.prepared c K).read w u) (inst2 A w u) (inst2 B w u))
  change inst2 (two*sndT (fstT shared)) w u = two*inst2 (sndT (fstT shared)) w u
  simp [inst2,two,one]

#print axioms read_section_lift
#print axioms read_install_sections
#print axioms read_section_program

end MotionPair
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
