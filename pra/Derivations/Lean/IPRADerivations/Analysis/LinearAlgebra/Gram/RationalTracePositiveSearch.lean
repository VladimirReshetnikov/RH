import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchCells

/-! # A positive term forces the full section in the rank search

A shared section has zero coupled term. The full case recovers the
original trace action, the product determinant and the minor size. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i V U : PTm n}

theorem CellSource.full_of_positive (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (pos : Γ ⊢[PRAAx] le one x.term)
    (ok : Γ ⊢[PRAAx] p.searchCell x z u N f X) :
    let h := two*f
    let V := z.byRank (basisTraceGram p.E p.C h) p.g u h x.rank
    Γ ⊢[PRAAx] p.fullCell x z V u N f X := by
  intro h V
  have cases := select_cell a.metric (a.rank_of_search lin ok)
  ipra_rcases cases as full | shared with [pos]
  · exact full
  have zero := (a.wk.shared_ready shared).2
  exact .botE _ ((OrderTactics.ne_zero_of_one_le pos).impE zero)

theorem source_of_full (full : Γ ⊢[PRAAx] p.fullCell x z V u N f X)
    (action : Γ ⊢[PRAAx] U ≐ z.sectionAction p.g u (two*f) V) :
    Γ ⊢[PRAAx] p.sourceTests x z U u N f X := by
  have eq := action.eqTrans (z.sectionAction_congr p.g u (two*f) full.andE₂.andE₁)
  have prod := full.andE₂.andE₂
  exact .andI prod.andE₂.andE₁ (.andI eq (.andI prod.andE₁ prod.andE₂.andE₂))

#print axioms CellSource.full_of_positive
#print axioms source_of_full

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
