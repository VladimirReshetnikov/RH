import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankSection

/-! # Supply the section identities from product data and the rank

Only the minor test depends on the rank. Both branches read the same
coupled determinant on the original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralPlane (lattice)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rankCell (p : TraceProgram n) (x : CutData n) (z : FrameModel n) (u N f X : PTm n) :=
  p.termValue x z u N f X ⋏
    ((lt z.blocks x.rank ⋏ p.fullMinor x z u N f X) ⋎
      (le x.rank z.blocks ⋏ p.sharedMinor x z u N f X))

theorem select_cell {p : TraceProgram n} {x : CutData n} {z : FrameModel n} {u N f X : PTm n}
    (metric : z.metric = lattice N p.g z.blocks (two*f))
    (ok : Γ ⊢[PRAAx] p.rankCell x z u N f X) :
    let h := two*f
    let T := basisTraceGram p.E p.C h
    let V := z.byRank T p.g u h x.rank
    Γ ⊢[PRAAx] p.fullCell x z V u N f X ⋎ p.sharedCell x z V u N f X := by
  intro h T V
  unfold rankCell at ok
  ipra_rcases ok as ⟨value,minor⟩
  ipra_rcases minor as ⟨high,prod⟩ | ⟨low,prod⟩ with [value]
  · exact .orI₁ (.andI (le_of_lt high) (.andI (z.byRank_full T p.g u h x.rank high) (.andI value prod)))
  · have code := z.byRank_shared T p.g u h x.rank low
    unfold FrameModel.lowerSection at code
    rw [metric] at code
    exact .orI₂ (.andI low (.andI code (.andI value prod)))

#print axioms select_cell

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
