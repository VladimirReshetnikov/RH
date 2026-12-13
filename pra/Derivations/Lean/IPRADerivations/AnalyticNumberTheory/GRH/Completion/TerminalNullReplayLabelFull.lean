import IPRADerivations.Foundations.AffineBandCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionCellDiagram

/-! A canonical fibre occupying all the available rows enumerates them in order.
For a rectangular site this follows from the common dimension and the bound on the rank. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.AffineBandCount (rank_add_le)
open SourceCoefficientReductionFibre (colourMask colourData fibreRows fibreSize fibre_row_below
  fibre_size_at_row fibre_size_le)
open SourceCoefficientReductionCellDiagram (cellDiagram cell_dimension_at cell_label_at)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open TerminalFillingProductAction (dimension)
open TerminalSourceFamilyTable (columns)
open MinorSite (diagram count)
open MinorAxis (setup)
open MinorSource (records)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_row (S q j r : PTm n) (full : Γ ⊢[PRAAx] le q (fibreSize S q j))
    (hr : Γ ⊢[PRAAx] lt r (fibreSize S q j)) :
    Γ ⊢[PRAAx] entry (fibreRows S q j) r ≐ r := by
  let i := entry (fibreRows S q j) r
  have rank := fibre_size_at_row S q j r hr
  have endpoint := eq_add_of_le (le_of_lt (fibre_row_below S q j r hr))
  have bound := rank_add_le (Γ := Γ) colourMask (colourData S j) i (monus q i)
  have left : Γ ⊢[PRAAx] fibreSize S (i + monus q i) j ≐ fibreSize S q j :=
    congrAp2 _ endpoint.eqSymm (.eqRefl (colourData S j))
  exact le_antisymm (le_of_add_le_add_right (le_trans
    (le_congr endpoint (.eqRefl _) full) (le_congr left (congrAdd rank (.eqRefl _)) bound)))
    (le_congr rank (.eqRefl _) (fibre_size_le S i j))

theorem full_label (D E V G C m Q b S q c s j r k : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j (count D s))
    (cellular : Γ ⊢[PRAAx] diagram D s ≐ cellDiagram S q c)
    (column : Γ ⊢[PRAAx] lt j (columns S)) (limited : Γ ⊢[PRAAx] le q m)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (entry (entry E s) s) r k ≐ pairT r k := by
  have f := prefix_fields _ _ _ _ _ _ _ _ _ _ shape hs hj
  have col := entry_congr cellular (.eqRefl j)
  have dim : Γ ⊢[PRAAx] m ≐ fibreSize S q j :=
    f.andE₁.eqSymm.eqTrans ((congrFst (congrSnd col)).eqTrans (cell_dimension_at S q c j column))
  have labels : Γ ⊢[PRAAx] scalarFields (fstT (entry (diagram D s) j)) 0 ≐
      scalarFields (fstT (entry (cellDiagram S q c) j)) 0 := by
    ipra_congr (scalarFields (var 0) 0 : PTm 1) with [congrFst col] using [subst_scalarFields]
  have bound := lt_congr (.eqRefl r) dim hr
  refine (entry_congr (entry_congr (f.andE₂.eqSymm.eqTrans labels) (.eqRefl r)) (.eqRefl k)).eqTrans ?_
  exact (cell_label_at S q c j r k column bound (lt_congr (.eqRefl k) dim hk)).eqTrans
    (congrPairT (full_row S q j r (le_congr (.eqRefl q) dim limited) bound) (.eqRefl _))

#print axioms full_row
#print axioms full_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
