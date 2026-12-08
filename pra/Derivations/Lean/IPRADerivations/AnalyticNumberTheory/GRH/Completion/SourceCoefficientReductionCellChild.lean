import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCellDiagram

/-!
# The cell diagram of a child of the family recurrence

Stage `r + 1` of the family table builds the family of the cell `(r + 1, c)` from the families of
the cells `(r, childAddress p w)`, where `p = profile S r c` and `w` runs over the interlacing words.
This module relates the diagram of the child cell to the diagram of its parent:

* `child_height_at`: the heights of the child are the shortened heights;
* `parent_dimension_of_colour`, `parent_dimension_of_other`: the parent has one more row in the
  columns of the colour of row `r` and the same rows in the other columns;
* `parent_fibre_old`, `parent_fibre_new`: the parent fibre lists the child fibre at the same
  positions, followed by the row `r` in the columns of its colour;
* `parent_label_old`: the labels of the child are the labels of the parent at the same positions.

A variable therefore has the same label in the parent and in the child, and the label matrix of the
child is the leading block of the label matrix of the parent.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCellChild

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open SourceCoefficientReductionCellDiagram
  (cellDiagram cellFibres cell_fibres_at cell_dimension_at cell_height_at cell_label_at)
open SourceCoefficientReductionFibre
  (fibreSize fibreRows fibre_size_succ_of_colour fibre_size_succ_of_other fibre_row_succ_old
    fibre_row_succ_new)
open TerminalBorderingColumns (shorterHeight)
open TerminalFillingProductAction (dimension height)
open TerminalSourceFamilyRowBounds (table_child_height)
open TerminalSourceFamilyTable (profile childAddress columns rowColours columnColours)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The heights of the child cell are the heights shortened by the interlacing word. -/
theorem child_height_at (S r c w j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] height (entry (cellDiagram S r (childAddress (profile S r c) w)) j) ≐
      shorterHeight (profile S r c) w j :=
  (cell_height_at S r _ j hj).eqTrans (table_child_height S r c w j hj)

/-- In a column of the colour of row `r`, the parent has one row more than the child. -/
theorem parent_dimension_of_colour (S r c c' j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (colour : Γ ⊢[PRAAx] entry (rowColours S) r ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] dimension (entry (cellDiagram S (succ r) c) j) ≐
      succ (dimension (entry (cellDiagram S r c') j)) :=
  (cell_dimension_at S (succ r) c j hj).eqTrans
    ((fibre_size_succ_of_colour S r j colour).eqTrans (congrSucc (cell_dimension_at S r c' j hj).eqSymm))

/-- In a column of another colour, the parent and the child have the same rows. -/
theorem parent_dimension_of_other (S r c c' j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (colour : Γ ⊢[PRAAx] neg (entry (rowColours S) r ≐ entry (columnColours S) j)) :
    Γ ⊢[PRAAx] dimension (entry (cellDiagram S (succ r) c) j) ≐
      dimension (entry (cellDiagram S r c') j) :=
  (cell_dimension_at S (succ r) c j hj).eqTrans
    ((fibre_size_succ_of_other S r j colour).eqTrans (cell_dimension_at S r c' j hj).eqSymm)

/-- The parent fibre lists the rows of the child fibre at the same positions. -/
theorem parent_fibre_old (S r j k : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hk : Γ ⊢[PRAAx] lt k (fibreSize S r j)) :
    Γ ⊢[PRAAx] entry (entry (cellFibres S (succ r)) j) k ≐ entry (entry (cellFibres S r) j) k :=
  (entry_congr (cell_fibres_at S (succ r) j hj) (.eqRefl k)).eqTrans
    ((fibre_row_succ_old S r j k hk).eqTrans (entry_congr (cell_fibres_at S r j hj) (.eqRefl k)).eqSymm)

/-- In a column of the colour of row `r`, the last row of the parent fibre is `r`. -/
theorem parent_fibre_new (S r j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (colour : Γ ⊢[PRAAx] entry (rowColours S) r ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] entry (entry (cellFibres S (succ r)) j) (fibreSize S r j) ≐ r :=
  (entry_congr (cell_fibres_at S (succ r) j hj) (.eqRefl _)).eqTrans (fibre_row_succ_new S r j colour)

/-- The labels of the child cell are the labels of the parent cell at the same positions. -/
theorem parent_label_old (S r c c' j k l : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hk : Γ ⊢[PRAAx] lt k (fibreSize S r j)) (hl : Γ ⊢[PRAAx] lt l (fibreSize S r j)) :
    Γ ⊢[PRAAx] cell (scalarFields (fstT (entry (cellDiagram S (succ r) c) j)) 0) k l ≐
      cell (scalarFields (fstT (entry (cellDiagram S r c') j)) 0) k l := by
  have grow := SourceCoefficientReductionFibre.fibre_size_mono (Γ := Γ) S r (succ r) j (le_succ_self r)
  have parent := cell_label_at S (succ r) c j k l hj (lt_of_lt_of_le hk grow) (lt_of_lt_of_le hl grow)
  have child := cell_label_at S r c' j k l hj hk hl
  exact parent.eqTrans ((congrPairT (fibre_row_succ_old S r j k hk) (.eqRefl l)).eqTrans child.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionCellChild
