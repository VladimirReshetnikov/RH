import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCell
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotDiagram

/-! A cell with at least one filling provides integral auxiliary columns.
Their entries are bounded by the row count to the total height of the cell. -/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open SourceCoefficientReductionCellDiagram (cellDiagram cellFits cell_height_at cell_fits_at
  cell_inputs_valid subst_cellFits subst_cellDiagram)
open SourceCoefficientReductionFibre (fibre_size_le)
open SourceCoefficientReductionIntegerReading (integral)
open SourceCoefficientReductionIntegralCoefficients (coefficient_table_integral)
open SourceCoefficientReductionPivotDiagram (diagram_degree_height_total)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalBorderingColumns (columnCount input_column_count)
open TerminalDiagramRadix (diagramDegree diagramRadix subst_diagramDegree)
open TerminalReferenceGram (count fits_of_entry)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns profile)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fitting (S q c : PTm n) (h : Γ ⊢[PRAAx] cellFits S q c) :
    Γ ⊢[PRAAx] heights (cellDiagram S q c) (columns S) q := by
  ipra_enter [hj] with [h] using [subst_cellFits,subst_cellDiagram,subst_columns]
  exact le_congr (cell_height_at _ _ _ _ hj).eqSymm (.eqRefl _)
    (le_trans (cell_fits_at _ _ _ _ h hj) (fibre_size_le _ _ _))

theorem degree (S q c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (h : Γ ⊢[PRAAx] cellFits S q c) :
    Γ ⊢[PRAAx] diagramDegree (cellDiagram S q c) (columns S) ≐ heightTotal S c := by
  have e : Γ ⊢[PRAAx] columnCount (profile S zero c) ≐ columns S := input_column_count _ _ _ _ _
  ipra_rw [e.eqSymm] using [subst_diagramDegree,subst_cellDiagram]
  exact diagram_degree_height_total _ _ S zero c q (cell_inputs_valid S zero c q hc h)

theorem short_cell (S q c i j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    (Γ ⊢[PRAAx] lt i (count D d)) → (Γ ⊢[PRAAx] lt j (width D d)) →
    (Γ ⊢[PRAAx] integral (cell (coefficients D d) i j) ⋏
      bounded (cell (coefficients D d) i j) (pw q (heightTotal S c)) one) := by
  intro D d hi hj
  have h := fits_of_entry S q c zero hc ht
  have e := congrPw (.eqRefl q) (degree S q c hc h)
  exact .andI (coefficient_table_integral (marked D d) (diagramRadix D d) d _ _ _ _ hi
    (Order.le_of_lt_succ hj))
    (bounded_radius_mono_one (le_congr (.eqRefl _) e (le_refl _)) (marked_bound D d q i j (fitting _ _ _ h) hi hj))

#print axioms fitting
#print axioms degree
#print axioms short_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
