import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedRows

/-! # Mixed motions on the distinguished plane lattice

The two matrices use a common chart. The rank, number of
hyperbolic pairs and ordinary row values determine the metric.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open RationalMatrixAlgebra (matEq)
open RationalIntegralPlane (lattice subst_ambient)
open RationalMetricGraph (Coordinates)
open MomentParameters (shared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure LatticePair (n : ℕ) where
  blocks : PTm n
  chart : Coordinates n
  transport : PTm n
  X : PTm n
  Y : PTm n

def LatticePair.motions (v : LatticePair 2) (g : PTm 2) : MotionPair 2 :=
  let h := two*sndT (fstT shared)
  let N := sndT (sndT shared)
  ⟨g+one+(v.blocks+v.blocks),v.blocks,v.chart,lattice N g v.blocks h,v.transport,v.X,v.Y⟩

namespace MotionPair

def latticeTests (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n)
    (s : Attachments n) (X q D i : PTm n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let w := (z.weightedFrame h s).witness X q D i
  let t := z.installWeighted d h
  let p := t.atRow true r
  let O := (t.frames true r w).O
  le one d.g ⋏
    p.latticeTests d.left (keys r).left w.left w.firstModel w.pair.back d.U O z.u r.N r.f ⋏
    p.latticeTests d.right (keys r).right w.right w.secondModel w.pair.forward d.V O z.u r.N r.f ⋏
    t.jointData true r w ⋏ (matEq d.U d.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem weighted_tests {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n}
    {s : Attachments n} {X q D i : PTm n}
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (ord : Γ ⊢[PRAAx] ((z.installWeighted d (two*r.f)).atRow true r).orderData r.f X q D i)
    (tests : Γ ⊢[PRAAx] z.latticeTests d r s X q D i) :
    Γ ⊢[PRAAx] z.weightedTests d r s X q D i := by
  dsimp only [latticeTests] at tests
  ipra_rcases tests as ⟨pos,left,right,joint,off⟩
  have field := (TraceProgram.of_order r.N ord).andE₁
  have l := TraceProgram.weighted_of_lattice (z := _) (by exact metric) field pos left
  have m := TraceProgram.weighted_of_lattice (z := _) (by exact metric) field pos right
  exact .andI (.andI l (.andI m joint)) off

end MotionPair

theorem LatticePair.read_metric (v : LatticePair 2) (d t : TraceDiagram 2)
    (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let z := (v.motions d.g).read w u
    let r := (t.output true c K).read w u
    z.G = lattice r.N (d.read w u).g z.blocks (two*r.f) := by
  intro z r
  change inst2 (lattice (sndT (sndT shared)) d.g v.blocks (two*sndT (fstT shared))) w u =
    lattice (inst2 (sndT (sndT shared)) w u) (inst2 d.g w u) (inst2 v.blocks w u)
      (two*inst2 (sndT (fstT shared)) w u)
  simp [lattice,inst2,subst_ambient,two,one]

#print axioms MotionPair.weighted_tests
#print axioms LatticePair.read_metric

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
