import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankCells

/-! # Read both computed cuts from the two original motions

The order, scales and weights belong to the installed sections.
They supply the same source hypotheses as for manually selected
cells. Use each original action's field linearity before transport. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalIntegralPlane (coordinates positiveAction lattice)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n}
variable {d : TraceDiagram n} {r : PairRow n} {P A X q D i : PTm n}

def searchCells (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) (A : PTm n) :=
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
    p.searchCell (keys r).left y z.u r.N r.f z.X ⋏
    p.searchCell (keys r).right v z.u r.N r.f z.Y ⋏
    (matEq base.U base.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem ranked_search
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (values : z.hasTests d r)
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (tests : Γ ⊢[PRAAx] z.searchCells d r A) :
    let h := two*r.f
    let T := basisTraceGram d.E d.C h
    let L := (z.sourceModel z.X h).byRank T d.g z.u h r.x.cut.rank
    let R := (z.sourceModel z.Y h).byRank T d.g z.u h r.y.cut.rank
    let t := z.installSections (z.selectActions d L R h) L R h
    let p := t.atRow true r
    (Γ ⊢[PRAAx] p.orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r) →
    (Γ ⊢[PRAAx] (p.normalized r).rankedEntry) := by
  intro h T L R t p data
  dsimp only [searchCells] at tests
  ipra_rcases tests as ⟨geom,first,second,off⟩
  refine with_sources L R metric chart transport size values pos fit indices norm geom data ?_
  intro a b _ _
  have left := a.rank_of_search geom.andE₂.andE₂.andE₁ first
  have right := b.rank_of_search geom.andE₂.andE₂.andE₂.andE₁ second
  have both : Γ ⊢[PRAAx] z.rankCells d r A :=
    .andI geom (.andI left (.andI right off))
  exact ranked_selected L R metric chart transport size values pos fit indices norm
    (select_cells metric both) data

#print axioms ranked_search

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
