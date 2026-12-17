import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSignCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchCells

/-! # Use both contributions of a mixed pair in the computed cut search -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalIntegralPlane (coordinates positiveAction lattice)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n}
variable {d : TraceDiagram n} {r : PairRow n} {P A X q D i M₁ M₂ m : PTm n}

def signCells (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) (A M₁ M₂ m : PTm n) :=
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
    p.signCell (keys r).left y A z.u r.N r.f z.X M₁ m ⋏
    p.signCell (keys r).right v A z.u r.N r.f z.Y M₂ m ⋏
    (matEq base.U base.V b b ⟶ (r.x.cut.term ≐ zero ⋎ r.y.cut.term ≐ zero))

theorem search_of_signs (L R : PTm n)
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (values : z.hasTests d r)
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (kept : Γ ⊢[PRAAx] neg (matEq M₁ (zeroMat m m) m m) ⋏ neg (matEq M₂ (zeroMat m m) m m))
    (tests : Γ ⊢[PRAAx] z.signCells d r A M₁ M₂ m) :
    let h := two*r.f
    let t := z.installSections (z.selectActions d L R h) L R h
    let p := t.atRow true r
    (Γ ⊢[PRAAx] p.orderData r.f X q D i ⋏ t.scales r.f ⋏ t.weights r) →
    (Γ ⊢[PRAAx] z.searchCells d r A) := by
  intro h t p data
  dsimp only [signCells] at tests
  ipra_rcases tests as ⟨geom,first,second,off⟩
  refine with_sources L R metric chart transport size values pos fit indices norm geom data ?_
  intro a b _ _
  have left := a.search_of_signs geom.andE₂.andE₂.andE₁ kept.andE₁ first
  have right := b.search_of_signs geom.andE₂.andE₂.andE₂.andE₁ kept.andE₂ second
  exact .andI geom (.andI left (.andI right off))

#print axioms search_of_signs

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
