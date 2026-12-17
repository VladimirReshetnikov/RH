import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellChoices

/-! # Choose both trace cells inside iPRA

Each side of a retained row may use the full product or a shared
tail. Eliminate both disjunctions in the context of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalIntegralPlane (coordinates positiveAction lattice)
open RationalMatrixAlgebra (matEq)
open TraceProgram (SharedColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n}
variable {d : TraceDiagram n} {r : PairRow n} {P A X q D i : PTm n}

def selectedCells (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n)
    (P A L R : PTm n) (c e : SharedColumns n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let base := z.selectActions d L R h
  let p := (z.installSections base L R h).atRow true r
  let y := z.sourceModel z.X h
  let v := z.sourceModel z.Y h
  let left := p.fullCell (keys r).left y L z.u r.N r.f z.X
  let right := p.fullCell (keys r).right v R z.u r.N r.f z.Y
  z.sourceGeometry d r A ⋏
    (left ⋎ p.sharedCell (keys r).left y c P L z.u r.N r.f) ⋏
    (right ⋎ p.sharedCell (keys r).right v e P R z.u r.N r.f) ⋏
    (left ⋏ right ⟶ matEq base.U base.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem ranked_selected (L R : PTm n) (c e : SharedColumns n)
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (values : z.hasTests d r)
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (tests : Γ ⊢[PRAAx] z.selectedCells d r P A L R c e) :
    let h := two*r.f
    let t := z.installSections (z.selectActions d L R h) L R h
    let p := t.atRow true r
    (Γ ⊢[PRAAx] p.orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r) →
    (Γ ⊢[PRAAx] (p.normalized r).rankedEntry) := by
  intro h t p data
  dsimp only [selectedCells] at tests
  ipra_rcases tests as ⟨geom,first,second,off⟩
  ipra_rcases first as l | l with [pos,fit,indices,norm,geom,data,second,off]
  all_goals ipra_rcases second as m | m with [pos,fit,indices,norm,geom,data,l,off]
  all_goals
    refine ranked_of_choices L R c e metric chart transport size values pos fit indices norm geom
      data ?_ ?_ off
  all_goals first | exact Or.inl l | exact Or.inr l | exact Or.inl m | exact Or.inr m

#print axioms ranked_selected

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
