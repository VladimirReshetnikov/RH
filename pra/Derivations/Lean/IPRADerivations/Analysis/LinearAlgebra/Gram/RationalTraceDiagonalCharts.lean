import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramLatticeRows

/-! # Compute the lifts on the diagonal from two independent trace-weighted charts

The action is shared. The charts and the splits of their ambient columns
can differ. Both use the full determinant, with the common
denominator cleared on the term and the column index. The two index checks still refer to the original test rows. -/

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
  d.storedOrder.withWeighted z.left z.right z.u (two*sndT (fstT shared))

def frame (z : DiagonalCharts) (w u X q D i : PTm n) (s : DiagonalData n) : Diagonal n :=
  ⟨⟨inst2 z.u w u, X, q, D, i, s.pair, readFrame z.left w u, readFrame z.right w u,
    s.left, s.right⟩, s.first, s.second⟩

theorem prepare_charts (d : TraceDiagram 2) (v w : FrameModel 2) (m h : PTm 2)
    (c : Cut 2) (K : PTm 2) :
    (d.storedOrder.withWeighted v w m h).prepared c K = (d.prepared c K).withWeighted v w m h := by
  simp only [prepared,crossWeights,storedOrder,withScale,withWeighted,TraceLift.fromWeighted,
    TraceLift.slice]

theorem read_program (z : DiagonalCharts) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := (z.program d).prepared c K
    let r := (p.output false c K).read w u
    p.read w u = ((d.prepared c K).read w u).withWeighted (readFrame z.left w u)
      (readFrame z.right w u) (inst2 z.u w u) (two*r.f) := by
  intro p r
  unfold p program
  rw [prepare_charts,read_weighted_diagram]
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
    t.weightedData false r a.toWitness ⋏
      (p.read (var 0) (Syn.shift u)).diagonalComparison r a (Syn.shift b))

theorem diagonal_rows (z : DiagonalCharts) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u b X q D i : PTm n) (s : DiagonalData (n+1)) :
    let d' := d.limited c K z.u
    let p := (z.program d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output false c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders false c K J u X q D i) →
    (Γ ⊢[PRAAx] z.rows d' c K J u b X q D i s) →
    let r := (p.output false c K).read (var 0) (Syn.shift u)
    let t := p.read (var 0) (Syn.shift u)
    (Γ ⊢[PRAAx] (p.build false c K).diagonalRows c K J u b
      (t.indices r (z.row u X q D i s) (Syn.shift b))) := by
  intro d' p pos ord checks r t
  refine .allI (.impI ?_)
  have test := checks.allOpen.wk.impE Prf.hyp0
  have good := pos.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    d p false c K z.u (var 0) (Syn.shift u)
  have eq := z.read_program d' c K (var 0) (Syn.shift u)
  have cmp := test.andE₂
  rw [read_source]
  dsimp only [t,p] at eq data cmp ⊢
  rw [eq] at data cmp ⊢
  ipra_rcases data as ⟨order,scale,weights⟩
  have lifted := weighted_lifts (w := (z.row u X q D i s).toWitness) good fit
    test.andE₁ order scale weights
  ipra_rcases lifted as ⟨_,_,left,right,both⟩
  exact diagonal_of_lifts (z := z.row u X q D i s) good both cmp left right

#print axioms read_program
#print axioms diagonal_rows

end DiagonalCharts

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
