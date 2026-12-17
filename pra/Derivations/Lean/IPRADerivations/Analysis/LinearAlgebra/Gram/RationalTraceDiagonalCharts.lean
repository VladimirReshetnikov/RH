import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramSlice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramLatticeRows

/-! # Compute the lifts on the diagonal from two independent charts

The action is shared. The charts and the splits of their ambient columns
can differ. The two index checks still refer to the original test rows. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open MomentParameters (shared)

structure DiagonalCharts where
  u : PTm 2
  left : FrameModel 2
  right : FrameModel 2

structure DiagonalData (n : ℕ) where
  pair : FramePair n
  left : TraceLift.Corrections n
  right : TraceLift.Corrections n
  first : EntryIndex n
  second : EntryIndex n

namespace DiagonalCharts

variable {n : ℕ} {Γ : List (Fm PTm n)}

def program (z : DiagonalCharts) (d : TraceDiagram 2) :=
  d.withCharts z.left z.right z.u (two*sndT (fstT shared))

def frame (z : DiagonalCharts) (w u X q D i : PTm n) (s : DiagonalData n) : Diagonal n :=
  ⟨⟨inst2 z.u w u, X, q, D, i, s.pair, readFrame z.left w u, readFrame z.right w u,
    s.left, s.right⟩, s.first, s.second⟩

theorem prepare_charts (d : TraceDiagram 2) (v w : FrameModel 2) (m h : PTm 2)
    (c : Cut 2) (K : PTm 2) :
    (d.withCharts v w m h).prepared c K = (d.prepared c K).withCharts v w m h := by
  simp only [prepared,crossWeights,storedOrder,withScale,withCharts,TraceLift.fromChart,
    TraceLift.slice]

theorem read_program (z : DiagonalCharts) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := (z.program d).prepared c K
    let r := (p.output false c K).read w u
    p.read w u = ((d.prepared c K).read w u).withCharts (readFrame z.left w u)
      (readFrame z.right w u) (inst2 z.u w u) (two*r.f) := by
  intro p r
  unfold p program
  rw [prepare_charts,read_charts]
  have size : inst2 (two*sndT (fstT shared)) w u = two*r.f := by
    change inst2 (two*sndT (fstT shared)) w u = two*inst2 (sndT (fstT shared)) w u
    simp [inst2,two,one]
  rw [size]

def row (z : DiagonalCharts) (u X q D i : PTm n) (s : DiagonalData (n+1)) :=
  z.frame (var 0) (Syn.shift u) (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i) s

def rows (z : DiagonalCharts) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u b X q D i : PTm n) (s : DiagonalData (n+1)) :=
  let p := (z.program d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output false c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    let a := z.row u X q D i s
    t.sliceTests false r a.toWitness ⋏ t.diagonalComparison r a (Syn.shift b))

theorem diagonal_rows (z : DiagonalCharts) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u b X q D i : PTm n) (s : DiagonalData (n+1)) :
    let d' := d.limited c K z.u
    let p := (z.program d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output false c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders false c K J u X q D i) →
    (Γ ⊢[PRAAx] z.rows d' c K J u b X q D i s) →
    (Γ ⊢[PRAAx] p.diagonalRows c K J u b (z.row u X q D i s)) := by
  intro d' p pos ord checks
  refine .allI (.impI ?_)
  have test := checks.allOpen.wk.impE Prf.hyp0
  have hn := (pos.allOpen.wk.impE Prf.hyp0).andE₂.andE₂
  have data := ord.allOpen.wk.impE Prf.hyp0
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    d p false c K z.u (var 0) (Syn.shift u)
  have eq := z.read_program d' c K (var 0) (Syn.shift u)
  dsimp only [p] at eq data ⊢
  rw [eq] at data ⊢
  ipra_rcases data as ⟨order,scale,weights⟩
  let r := (p.output false c K).read (var 0) (Syn.shift u)
  have geo := lattice_of_slices hn fit test.andE₁ (TraceProgram.of_order r.N order).andE₁
  exact .andI (.andI order (.andI scale (.andI weights geo))) test.andE₂

#print axioms read_program
#print axioms diagonal_rows

end DiagonalCharts

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
