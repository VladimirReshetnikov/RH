import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphRead

/-! # Prepare the two graph lifts before reading a scan row -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open MomentParameters (shared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def graphProgram (z : MotionPair 2) (d : TraceDiagram 2) :=
  z.installGraphs d.storedOrder (two*sndT (fstT shared))

theorem prepare_graph (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) :
    (z.graphProgram d).prepared c K =
      z.installGraphs (d.prepared c K) (two*sndT (fstT shared)) := by
  simp only [graphProgram,installGraphs,prepared,crossWeights,storedOrder,withScale,
    withGraphs,onGraph,TraceLift.graph]

theorem read_graph_program (z : MotionPair 2) (mix : Bool) (d : TraceDiagram 2) (c : Cut 2)
    (K : PTm 2) (w u : PTm n) :
    let p := (z.graphProgram d).prepared c K
    let r := (p.output mix c K).read w u
    p.read w u = (z.read w u).installGraphs ((d.prepared c K).read w u) (two*r.f) := by
  intro p r
  unfold p
  rw [prepare_graph,read_install_graphs]
  apply congrArg ((z.read w u).installGraphs ((d.prepared c K).read w u))
  change inst2 (two*sndT (fstT shared)) w u = two*inst2 (sndT (fstT shared)) w u
  simp [inst2,two,one]

#print axioms read_graph_program

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
