import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeMotions

/-! # Mixed rank tests with a computed ambient lattice -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem MotionPair.ranked_at {A : PTm n} (m : MotionPair n) (base t : TraceDiagram n) (r : PairRow n)
    (X q D i P : PTm n)
    (metric : m.G = RationalIntegralPlane.lattice r.N base.g m.blocks (two*r.f))
    (chart : m.chart = RationalIntegralPlane.coordinates P r.N base.g m.blocks (two*r.f))
    (transport : m.transport = RationalIntegralPlane.positiveAction A r.N base.g m.blocks (two*r.f))
    (size : m.u = base.g+one+(m.blocks+m.blocks))
    (values : m.hasTests base r)
    (eq : t = m.installGraphs base (two*r.f))
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (good : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] base.fits r m.u)
    (data : Γ ⊢[PRAAx] (t.atRow true r).orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity t.E t.a t.C P r.N (two*r.f)) :
    (Γ ⊢[PRAAx] m.latticeTests base r P A X q D i) →
    (Γ ⊢[PRAAx] ((t.atRow true r).normalized r).rankedEntry) := by
  intro test
  subst t
  have graph := MotionPair.graph_data (mix := true) (d := base)
    metric chart transport size good.andE₁ good.andE₂.andE₁ good.andE₂.andE₂ data.andE₁ data.andE₂.andE₁ norm values indices test.andE₁
  exact MotionPair.graph_ranked (z := m) (s := m.attachments true r base P)
    good fit graph data test.andE₂

#print axioms MotionPair.ranked_at

namespace LatticePair

def rows (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) :=
  let z := v.motions d.g
  let p := (z.graphProgram d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    (z.read (var 0) (Syn.shift u)).latticeTests t r (inst2 storedMatrix (var 0) (Syn.shift u))
      (inst2 v.positive (var 0) (Syn.shift u))
      (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i))

theorem ranked (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) :
    let z := v.motions d.g
    let d' := (z.withTests d c K).limited c K z.u
    let p := (z.graphProgram d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] p.similarities true c K J u) →
    (Γ ⊢[PRAAx] p.indexRows true c K J u) →
    (Γ ⊢[PRAAx] v.rows d' c K J u X q D i) →
    (Γ ⊢[PRAAx] (p.output true c K).rankedTable J u) := by
  intro z d' p pos ord sims indices checks
  let r := (p.output true c K).read (var 0) (Syn.shift u)
  let m := z.read (var 0) (Syn.shift u)
  refine .allI (.impI ?_)
  have row := checks.allOpen.wk.impE Prf.hyp0
  have norm := sims.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have good := pos.allOpen.wk.impE Prf.hyp0
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    (z.withTests d c K) p true c K z.u (var 0) (Syn.shift u)
  let base := (d'.prepared c K).read (var 0) (Syn.shift u)
  unfold output
  rw [TraceProgram.read_raw,read_source]
  exact m.ranked_at base (p.read (var 0) (Syn.shift u)) r (Syn.shift X) (Syn.shift q) (Syn.shift D)
    (Syn.shift i) (inst2 storedMatrix (var 0) (Syn.shift u))
    (v.read_metric true d p c K (var 0) (Syn.shift u))
    (v.read_chart true d p c K (var 0) (Syn.shift u))
    (v.read_transport true d p c K (var 0) (Syn.shift u)) (v.read_size d (var 0) (Syn.shift u))
    (z.read_tests true d p c K (var 0) (Syn.shift u))
    (z.read_graph_program true d' c K (var 0) (Syn.shift u))
    (indices.allOpen.wk.impE Prf.hyp0) good fit data norm row

#print axioms ranked

end LatticePair

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
