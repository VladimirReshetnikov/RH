import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePositiveSearch
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenSameCell
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCellWidths

/-! # Recover both diagonal lattice tests from positive action labels

Read the first action into the diagram. The second has exactly the
same code. Positivity forces both full products and supplies enough
room for all standard columns in both projected image bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalIntegralPlane (coordinates positiveAction lattice)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram (MotionPair fixedIndices)
open TraceDiagram.MotionPair (with_sources cell_ranks_of_blocks)
open TraceProgram (source_of_full)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {z : MotionPair n} {d : TraceDiagram n} {r : PairRow n} {P A X q D i : PTm n}

def firstAction (z : MotionPair n) (d : TraceDiagram n) (r : PairRow n) :=
  let h := two*r.f
  let T := basisTraceGram d.E d.C h
  let y := z.sourceModel z.X h
  y.sectionAction d.g z.u h (y.byRank T d.g z.u h r.x.cut.rank)

theorem diagonal_data
    (metric : z.G = lattice r.N d.g z.blocks (two*r.f))
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (size : z.u = d.g+one+(z.blocks+z.blocks))
    (values : z.hasTests d r)
    (pos : Γ ⊢[PRAAx] TraceProgram.positive r)
    (fit : Γ ⊢[PRAAx] d.fits r z.u)
    (indices : Γ ⊢[PRAAx] fixedIndices r)
    (norm : Γ ⊢[PRAAx] RationalCoupled.traceSimilarity d.E d.a d.C P r.N (two*r.f))
    (geometry : Γ ⊢[PRAAx] z.sourceGeometry d r A)
    (act : Γ ⊢[PRAAx] d.U ≐ firstAction z d r)
    (cell : Γ ⊢[PRAAx] sameCell z d r)
    (data : Γ ⊢[PRAAx] (d.atRow false r).orderData r.f X q D i ⋏ d.scales r.f ⋏ d.weights r) :
    Γ ⊢[PRAAx] z.latticeDataAt false d r P A X q D i := by
  let h := two*r.f
  let T := basisTraceGram d.E d.C h
  let L := (z.sourceModel z.X h).byRank T d.g z.u h r.x.cut.rank
  let R := (z.sourceModel z.Y h).byRank T d.g z.u h r.y.cut.rank
  refine with_sources (X := X) (q := q) (D := D) (i := i)
    L R metric chart transport size values pos fit indices norm geometry data ?_
  intro a b _ _
  dsimp only [MotionPair.sourceGeometry] at geometry
  ipra_rcases geometry as ⟨positive,lin,hx,hy,vol,forms⟩
  have left := a.full_of_positive hx cell.andE₁.andE₁ cell.andE₂.andE₁
  have right := b.full_of_positive hy cell.andE₁.andE₂.andE₁ cell.andE₂.andE₂
  have rightAct := act.eqTrans cell.andE₁.andE₂.andE₂
  refine .andI positive (.andI lin (.andI hx (.andI hy (.andI vol (.andI forms ?_)))))
  exact .andI (source_of_full left act) (.andI (source_of_full right rightAct)
    (cell_ranks_of_blocks (z := z) (r := r) d left.andE₁ right.andE₁))

#print axioms diagonal_data

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
