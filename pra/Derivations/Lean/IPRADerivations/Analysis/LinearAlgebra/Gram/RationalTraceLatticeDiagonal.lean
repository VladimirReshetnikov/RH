import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeRows

/-! # Diagonal index tests on the computed plane lattice

Keep the two lifts distinct. Both use the stored similarity and the
same action. The index tests use the original rows.
The graph presentation adds zero columns to each test automatically. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure DiagonalAttachments (n : ℕ) where
  first : EntryIndex n
  second : EntryIndex n

def MotionPair.diagonal (z : MotionPair n) (r : PairRow n)
    (d : TraceDiagram n) (P X q D i b : PTm n) (s : DiagonalAttachments n) : Diagonal n :=
  let a := z.u*(two*r.f)
  ⟨(z.weightedFrame (two*r.f) (z.attachments false r d P)).witness X q D i,
    s.first.onGraph d.left.m a r.f b, s.second.onGraph d.right.m a r.f b⟩

def MotionPair.originalComparison (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n)
    (s : DiagonalAttachments n) (b : PTm n) :=
  let a := z.u*(two*r.f)
  le one r.x.cut.term ⋏ le one r.y.cut.term ⋏
    s.first.check d.left.R a r.f b ⋏ s.second.check d.right.R a r.f b

theorem MotionPair.diagonal_at {A : PTm n} (m : MotionPair n) (base t : TraceDiagram n) (r : PairRow n)
    (X q D i b P : PTm n) (s : DiagonalAttachments n)
    (metric : m.G = RationalIntegralPlane.lattice r.N base.g m.blocks (two*r.f))
    (chart : m.chart = RationalIntegralPlane.coordinates P r.N base.g m.blocks (two*r.f))
    (transport : m.transport = RationalIntegralPlane.positiveAction A r.N base.g m.blocks (two*r.f))
    (size : m.u = base.g+one+(m.blocks+m.blocks))
    (values : m.hasTests base r)
    (eq : t = m.installGraphs base (two*r.f))
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (good : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] base.fits r m.u)
    (data : Γ ⊢[PRAAx] (t.atRow false r).orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity t.E t.a t.C P r.N (two*r.f)) :
    let a := m.diagonal r base P X q D i b s
    (Γ ⊢[PRAAx] m.latticeDataAt false base r P A X q D i ⋏ m.originalComparison base r s b) →
    (Γ ⊢[PRAAx] (t.atRow false r).diagonal r (t.indices r a b) b) := by
  intro a test
  subst t
  ipra_rcases data as ⟨order,scale,weights⟩
  have rows := MotionPair.graph_data (mix := false) (d := base)
    metric chart transport size good.andE₁ good.andE₂.andE₁ good.andE₂.andE₂ order scale norm values indices test.andE₁
  have lifted := graph_lifts (w := a.toWitness) good fit rows order scale weights
  ipra_rcases lifted as ⟨_,_,left,right,both⟩
  have cmp := test.andE₂
  dsimp only [originalComparison] at cmp
  ipra_rcases cmp as ⟨hx,hy,ix,iy⟩
  exact diagonal_of_lifts (z := a) good both (.andI hx (.andI hy
    (.andI (EntryIndex.check_graph base.left.m base.left.R _ ix)
      (EntryIndex.check_graph base.right.m base.right.R _ iy)))) left right

#print axioms MotionPair.diagonal_at

def MotionPair.sameRows (z : MotionPair 2) (A : PTm 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u b X q D i : PTm n) (s : DiagonalAttachments (n+1)) :=
  let p := (z.graphProgram d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output false c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    let m := z.read (var 0) (Syn.shift u)
    m.latticeDataAt false t r (inst2 storedMatrix (var 0) (Syn.shift u))
      (inst2 A (var 0) (Syn.shift u))
      (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i) ⋏
      m.originalComparison t r s (Syn.shift b))

namespace LatticePair

theorem diagonal (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u b X q D i : PTm n) (s : DiagonalAttachments (n+1)) :
    let z := v.motions d.g
    let d' := (z.withTests d c K).limited c K z.u
    let p := (z.graphProgram d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output false c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders false c K J u X q D i) →
    (Γ ⊢[PRAAx] p.similarities false c K J u) →
    (Γ ⊢[PRAAx] p.indexRows false c K J u) →
    (Γ ⊢[PRAAx] z.sameRows v.positive d' c K J u b X q D i s) →
    let r := (p.output false c K).read (var 0) (Syn.shift u)
    let t := p.read (var 0) (Syn.shift u)
    let m := z.read (var 0) (Syn.shift u)
    let a := m.diagonal r ((d'.prepared c K).read (var 0) (Syn.shift u))
      (inst2 storedMatrix (var 0) (Syn.shift u))
      (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i) (Syn.shift b) s
    (Γ ⊢[PRAAx] (p.build false c K).diagonalRows c K J u b (t.indices r a (Syn.shift b))) := by
  intro z d' p pos ord sims indices checks r t m a
  refine .allI (.impI ?_)
  have test := checks.allOpen.wk.impE Prf.hyp0
  have good := pos.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have norm := sims.allOpen.wk.impE Prf.hyp0
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    (z.withTests d c K) p false c K z.u (var 0) (Syn.shift u)
  let base := (d'.prepared c K).read (var 0) (Syn.shift u)
  rw [read_source]
  exact m.diagonal_at base t r (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i)
    (Syn.shift b) (inst2 storedMatrix (var 0) (Syn.shift u)) s
    (v.read_metric false d p c K (var 0) (Syn.shift u))
    (v.read_chart false d p c K (var 0) (Syn.shift u))
    (v.read_transport false d p c K (var 0) (Syn.shift u)) (v.read_size d (var 0) (Syn.shift u))
    (z.read_tests false d p c K (var 0) (Syn.shift u))
    (z.read_graph_program false d' c K (var 0) (Syn.shift u))
    (indices.allOpen.wk.impE Prf.hyp0) good fit data norm test

#print axioms diagonal

end LatticePair

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
