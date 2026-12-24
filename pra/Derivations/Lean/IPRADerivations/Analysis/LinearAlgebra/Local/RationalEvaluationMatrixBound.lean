import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerCells
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixStack
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisEntryBound

/-! # Integrality and height of the computed evaluation matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory decode_pair decode_rectangle)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalReciprocal (bound_congr)
open RationalEmbeddedLength (entries entries_at)
open RationalGaussianEmbedding (bounded_abs_iff embed_congr)
open RationalIntegralBlocks (integerRect integer_at integer_of_cells)
open RationalMatrixAlgebra (cell_congr)
open RationalMatrixMagnitude (entries_of_cells)
open RationalSupMetric (subst_denominatorOf)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q Q L Δ a : PTm 1}

theorem PlaceRows.tests.matrix_row (h : g.tests M x p n q Q L Δ)
    (dim : (p.d ≐ two*(n*q)) ∈ theory M x) (hq : le one q ∈ theory M x)
    (ha : lt a p.d ∈ theory M x) :
    ∃ Y, integerRect Y one p.d ∈ theory M x ∧ entries Y one p.d L ∈ theory M x ∧
      ∀ k, (cell (g.matrix p.d q) a k ≐ cell Y zero k) ∈ theory M x := by
  obtain ⟨b,hb,which⟩ := decode_pair dim ha
  obtain ⟨i,j,hi,hj,eq⟩ := decode_rectangle hb hq
  have t := h i j hi hj
  rcases which with e | e
  · refine ⟨_,t.realRow,t.entries.1,?_⟩
    intro k
    ipra_derive [dim,hi,hj,eq,e]
    exact (cell_congr (.eqRefl _) (e.eqTrans (congrAdd (congrMul eq (.eqRefl _)) (.eqRefl _)))
      (.eqRefl k)).eqTrans (g.matrix_real k dim hi hj)
  · refine ⟨_,t.imagRow,t.entries.2,?_⟩
    intro k
    ipra_derive [dim,hi,hj,eq,e]
    exact (cell_congr (.eqRefl _) (e.eqTrans (congrAdd (congrMul eq (.eqRefl _)) (.eqRefl _)))
      (.eqRefl k)).eqTrans (g.matrix_imag k dim hi hj)

theorem PlaceRows.tests.matrix_bounds (h : g.tests M x p n q Q L Δ)
    (dim : (p.d ≐ two*(n*q)) ∈ theory M x) (hq : le one q ∈ theory M x) :
    integerRect (g.matrix p.d q) p.d p.d ∈ theory M x ∧
      entries (g.matrix p.d q) p.d p.d L ∈ theory M x := by
  constructor
  · apply integer_of_cells
    intro i j hi hj
    obtain ⟨Y,iy,_,eq⟩ := h.matrix_row dim hq hi
    ipra_derive [iy,hj,e := eq j]
    ipra_rw [e] using [subst_denominatorOf]
    exact integer_at iy (le_refl one) hj
  · apply entries_of_cells
    intro i j hi hj
    obtain ⟨Y,_,cap,eq⟩ := h.matrix_row dim hq hi
    ipra_derive [cap,hj,e := eq j]
    exact (bounded_abs_iff _ _ (le_refl one)).iffMp
      (bound_congr (embed_congr e.eqSymm) (.eqRefl _) (.eqRefl _) (entries_at cap (le_refl one) hj))

#print axioms PlaceRows.tests.matrix_row
#print axioms PlaceRows.tests.matrix_bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
