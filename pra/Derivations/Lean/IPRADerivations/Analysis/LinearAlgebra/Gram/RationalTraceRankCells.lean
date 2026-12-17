import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSelectedCells

/-! # Two rank-selected cells in a mixed row

The row supplies the products for its two ranks. The only joint
condition beyond source geometry excludes equal actions with two
nonzero terms. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalIntegralPlane (lattice)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rankCells (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) (P A : PTm n) :=
  let h := two*r.f
  let b := (d.g+one)*h
  let T := basisTraceGram d.E d.C h
  let y := z.sourceModel z.X h
  let v := z.sourceModel z.Y h
  let L := y.byRank T d.g z.u h r.x.cut.rank
  let R := v.byRank T d.g z.u h r.y.cut.rank
  let base := z.selectActions d L R h
  let p := d.atRow true r
  z.sourceGeometry d r A ⋏
    p.rankCell (keys r).left y P z.u r.N r.f z.X ⋏
    p.rankCell (keys r).right v P z.u r.N r.f z.Y ⋏
    (matEq base.U base.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem select_cells {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n} {P A : PTm n}
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (ok : Γ ⊢[PRAAx] z.rankCells d r P A) :
    let h := two*r.f
    let T := basisTraceGram d.E d.C h
    let L := (z.sourceModel z.X h).byRank T d.g z.u h r.x.cut.rank
    let R := (z.sourceModel z.Y h).byRank T d.g z.u h r.y.cut.rank
    Γ ⊢[PRAAx] z.selectedCells d r P A L R := by
  intro h T L R
  dsimp only [rankCells] at ok
  ipra_rcases ok as ⟨geom,first,second,off⟩
  exact .andI geom (.andI (TraceProgram.select_cell metric first)
    (.andI (TraceProgram.select_cell metric second) (.impI off.wk)))

#print axioms select_cells

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
