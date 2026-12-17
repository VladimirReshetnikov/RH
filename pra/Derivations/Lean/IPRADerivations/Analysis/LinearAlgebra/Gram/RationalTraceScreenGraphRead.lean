import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenInstall

/-! # The graph extension preserves the data used in the diagonal lattice test -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra

variable {n : ℕ}

open TraceDiagram (MotionPair keys atRow)

theorem same_lattice {r s : PairRow n} (z : MotionPair n) (l : TraceDiagram n) (P A W Q D i : PTm n)
    (hr : keys r = keys s) :
    z.latticeDataAt false l r P A W Q D i = z.latticeDataAt false l s P A W Q D i := by
  have f : r.f = s.f := congrArg TraceInputs.f hr
  have N : r.N = s.N := congrArg TraceInputs.N hr
  have M : r.M = s.M := congrArg TraceInputs.M hr
  have a : r.x.cut.rank = s.x.cut.rank := congrArg (fun x => x.left.rank) hr
  have b : r.y.cut.rank = s.y.cut.rank := congrArg (fun x => x.right.rank) hr
  simp only [MotionPair.latticeDataAt,MotionPair.attachments,MotionPair.latticeFrames,
    MotionPair.cellRanks,atRow,hr,f,N,M,a,b]

theorem read_keys (d : TraceDiagram 2) (b : Cut 2) (K : PTm 2) (w u : PTm n) :
    keys ((d.output false b K).read w u) = (d.inputs b K).read w u := rfl

theorem graph_lattice (Z : TraceDiagram.MotionPair 2) (d : TraceDiagram 2) (b : Cut 2) (K : PTm 2)
    (w u : PTm n) (z : TraceDiagram.MotionPair n) (l : TraceDiagram n) (P A W Q D i : PTm n) :
    let p := (Z.graphProgram d).prepared b K
    let r := (p.output false b K).read w u
    let r₀ := ((d.prepared b K).output false b K).read w u
    z.latticeDataAt false l r P A W Q D i = z.latticeDataAt false l r₀ P A W Q D i := by
  intro p r r₀
  apply same_lattice
  dsimp only [r,r₀]
  rw [read_keys,read_keys]
  rfl

#print axioms same_lattice
#print axioms graph_lattice

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
