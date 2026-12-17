import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCharacterTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSharedDeterminant

/-! # Read a trace cell from the computed cut and its determinant size

Use the same choice as for the section. The source need only supply
one adjacent character value per position in the shared range. Neither branch requires
a separate nonvanishing or independence test. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBorderedColumns (minorBlock)
open RationalIntegralPlane
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TracePair (productMinor)
open private choose choose_low choose_high from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankSection

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i : PTm n}

theorem CellSource.wk {φ : Fm PTm n} (a : p.CellSource Γ l x z s P A u N f X J i) :
    p.CellSource (φ :: Γ) l x z s P A u N f X J i :=
  ⟨a.hf.wk,a.hn.wk,a.pos.wk,a.field.wk,a.top.wk,a.real.wk,a.sim.wk,
    a.metric,a.chart,a.size,a.motion,a.pre.wk,a.nx.wk,a.inv.wk,a.ix.wk,a.lin.wk,a.iso.wk,
    a.basis,a.width,a.coords,a.values,a.kept,a.image,a.gens,a.blocks,a.rowWidth,a.form,
    a.count,a.fit.wk,a.clear.wk,a.idx.wk,a.scale.wk⟩

def cutSize (M t h N rank : PTm n) :=
  let j := rank*h
  let D := minorBlock M j (monus (t*h) j) h
  choose rank t (pw N h*magnitude (determinant D j)) (productMinor M t h)

def searchCell (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (u N f X : PTm n) :=
  let h := two*f
  let d := u*h
  let M := sourceProducts X N p.g z.blocks h d
  x.rank ≐ cutRank X (p.g*h) d z.blocks h ⋏
    p.termValue x z u N f X ⋏ x.minor ≐ cutSize M z.blocks h N x.rank ⋏
    (le x.rank z.blocks ⟶ flagCharacters X p.g u z.blocks h)

theorem CellSource.rank_of_search (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (ok : Γ ⊢[PRAAx] p.searchCell x z u N f X) :
    Γ ⊢[PRAAx] p.rankCell x z u N f X := by
  dsimp only [searchCell,cutSize] at ok
  ipra_rcases ok as ⟨rank,value,size,tests⟩
  ipra_rcases lt_or_le z.blocks x.rank as high | low with [lin,rank,value,size,tests]
  · have nz := a.wk.full_determinant high rank
    exact .andI value (.orI₁ (.andI high (.andI nz (size.eqTrans (choose_high _ _ high)))))
  have flags := a.wk.comparisons_of_characters lin (tests.impE low)
  exact rank_of_first low value flags (a.wk.first_of_search lin low rank flags)
    (size.eqTrans (choose_low _ _ low)) (a.wk.shared_determinant lin low rank flags)

#print axioms CellSource.wk
#print axioms CellSource.rank_of_search

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
