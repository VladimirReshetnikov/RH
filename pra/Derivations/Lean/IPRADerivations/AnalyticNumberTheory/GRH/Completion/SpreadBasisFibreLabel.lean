import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCellDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSpecialization

/-! # Decode a shared variable of a cell diagram

A variable records a global row and a local column. The row colour
determines the fibre. Counting earlier rows of that colour recovers
the local row, even when several columns use the same variable. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.FibreLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count subst_count list subst_list)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields)
open GaussianFillingAction (matrices matrices_at)
open TerminalNullFrame.MinorSubst (evaluation_at)
open TerminalDiagramRadix (diagramLabelCount entry_le_code first_projection_le)
open TerminalSourceFamilyTable (columns rowColours subst_rowColours columnColours)
open SourceCoefficientReductionCellDiagram (cellDiagram cell_label_at cell_dimension_at)
open SourceCoefficientReductionFibre (colourMask colourData fibreRows subst_fibreRows
  fibreSize fibre_row_colour fibre_size_at_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def label (S q j r k : PTm n) := pairT (entry (fibreRows S q j) r) k

def colour (S x : PTm n) := entry (rowColours S) (fstT x)

def data (S x : PTm n) := pairT (rowColours S) (colour S x)

def index (S x : PTm n) := count colourMask (fstT x) (data S x)

def size (S q x : PTm n) := count colourMask q (data S x)

def rows (S q x : PTm n) := list colourMask q (data S x)

ipra_subst label
ipra_subst colour
ipra_subst data
ipra_subst index
ipra_subst size
ipra_subst rows

variable (S q j r k : PTm n) (hr : Γ ⊢[PRAAx] lt r (fibreSize S q j))

include hr in
theorem colour_at :
    Γ ⊢[PRAAx] colour S (label S q j r k) ≐ entry (columnColours S) j :=
  (entry_congr (.eqRefl _) (fst_pair _ _)).eqTrans (fibre_row_colour _ _ _ _ hr)

include hr in
theorem data_at : Γ ⊢[PRAAx] data S (label S q j r k) ≐ colourData S j :=
  congrPairT (.eqRefl _) (colour_at S q j r k hr)

include hr in
theorem index_at : Γ ⊢[PRAAx] index S (label S q j r k) ≐ r :=
  (congrAp2 _ (fst_pair _ _) (data_at S q j r k hr)).eqTrans (fibre_size_at_row S q j r hr)

include hr in
theorem size_at : Γ ⊢[PRAAx] size S q (label S q j r k) ≐ fibreSize S q j :=
  congrAp2 _ (.eqRefl _) (data_at S q j r k hr)

include hr in
theorem rows_at : Γ ⊢[PRAAx] rows S q (label S q j r k) ≐ fibreRows S q j := by
  unfold rows fibreRows
  ipra_rw [data_at S q j r k hr] using [subst_list]

theorem column_at : Γ ⊢[PRAAx] sndT (label S q j r k) ≐ k := snd_pair _ _

include hr in
/-- A shared variable uses the same colour block and the same two
local coordinates in every column where it occurs. -/
theorem shared {j' r' k' : PTm n} (hr' : Γ ⊢[PRAAx] lt r' (fibreSize S q j'))
    (e : Γ ⊢[PRAAx] label S q j r k ≐ label S q j' r' k') :
    Γ ⊢[PRAAx] (entry (columnColours S) j ≐ entry (columnColours S) j') ⋏ (r ≐ r') ⋏ (k ≐ k') := by
  refine .andI ((colour_at S q j r k hr).eqSymm.eqTrans
    (Prf.eqTrans ?_ (colour_at S q j' r' k' hr'))) (.andI
      ((index_at S q j r k hr).eqSymm.eqTrans (Prf.eqTrans ?_ (index_at S q j' r' k' hr')))
      ((column_at S q j r k).eqSymm.eqTrans ((congrSnd e).eqTrans (column_at S q j' r' k'))))
  · ipra_rw [e] using [subst_colour]
  · ipra_rw [e] using [subst_index]

theorem label_lt (S q c j r k : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hr : Γ ⊢[PRAAx] lt r (fibreSize S q j)) (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] lt (label S q j r k) (diagramLabelCount (cellDiagram S q c)) := by
  let D := cellDiagram S q c
  let E := scalarFields (fstT (entry D j)) 0
  have cap : Γ ⊢[PRAAx] le E D :=
    le_trans (first_projection_le _) (le_trans (first_projection_le _) (entry_le_code D j))
  exact lt_congr (cell_label_at S q c j r k hj hr hk) (.eqRefl _)
    (Order.lt_succ_of_le (le_trans (entry_le_code (entry E r) k) (le_trans (entry_le_code E r) cap)))

theorem matrix_label (S q c w j r k : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S))
    (hr : Γ ⊢[PRAAx] lt r (fibreSize S q j)) (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] cell (entry (matrices (cellDiagram S q c) w (columns S)) j) r k ≐
      entry w (label S q j r k) := by
  have dim := cell_dimension_at S q c j hj
  have mat := matrices_at (cellDiagram S q c) w (columns S) j hj
  exact (entry_congr (entry_congr mat (.eqRefl _)) (.eqRefl _)).eqTrans
    ((evaluation_at _ _ _ _ _ (lt_congr (.eqRefl _) dim.eqSymm hr) (lt_congr (.eqRefl _) dim.eqSymm hk)).eqTrans
      (entry_congr (.eqRefl _) (cell_label_at S q c j r k hj hr hk)))

#print axioms shared
#print axioms label_lt
#print axioms matrix_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.FibreLabel
