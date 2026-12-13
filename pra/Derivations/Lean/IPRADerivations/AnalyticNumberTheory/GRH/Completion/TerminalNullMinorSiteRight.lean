import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteFactors

/-! The retained right determinant reads a column of the original increasing polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct subst_choiceData)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open TerminalFillingMinorAction (minorTable subst_minorTable)
open TerminalFillingDiagramRows (decodedFilling subst_decodedFilling)
open TerminalFillingProductAction (fillingValid subst_fillingValid dimension subst_dimension height subst_height
  retainedFillingCount subst_retainedFillingCount retainedFillingWord subst_retainedFillingWord
  fillingRadix subst_fillingRadix leftFillingTerm rightFillingTerm compact_right_minor_at)
open private decoded_column_of_shape from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramFactors
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (diagram_row_at decoded_valid increasingFillings increasing_filling_at
  diagram_polynomial_at rowLabels subst_rowLabels label_matrix_at label_rows_at label_columns_at label_height_at)
open TerminalFillingProductAction (selectedLabelColumns subst_selectedLabelColumns selectedLabelColumn
  selected_label_column_at valid_at)
open TerminalFillingSelectedSpecialization (selectLabels subst_selectLabels selected_specialization)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)
open TerminalFillingPolynomialProduct (scalar_column_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_at (D d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j d) :
    let c := entry D j
    let E := scalarFields (fstT c) 0
    let Q := scalarFields (fstT c) 3
    let P := entry (decodedFilling D d i) j
    Γ ⊢[PRAAx] entry (entry (increasingPolynomials D d) i) j ≐
      pairT (selectLabels E P Q (height c)) (height c) := by
  let R := entry (increasingFillings D d) i
  refine (entry_congr (diagram_polynomial_at D (increasingFillings D d) d _ i hi) (.eqRefl j)).eqTrans ?_
  refine (selected_label_column_at (rowLabels D R d) d j hj).eqTrans ?_
  unfold selectedLabelColumn TerminalFillingPolynomialProduct.column
  have p := (label_rows_at D R d j hj).eqTrans (entry_congr (increasing_filling_at D d i hi) (.eqRefl j))
  ipra_congr (pairT (selectLabels (var 0) (var 1) (var 2) (var 3)) (var 3) : PTm 4)
    with [label_matrix_at D R d j hj,p,label_columns_at D R d j hj,label_height_at D R d j hj]
    using [subst_selectLabels]

theorem right_specialization (D b d z i j : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rightMinor D b d z i j ≐ inst2 TerminalFillingPolynomialProduct.scalarBody j
      (pairT (entry (increasingPolynomials D d) i) (pairT b z)) := by
  have e := retained_at D d i j hi hj
  refine (selected_specialization (scalarFields (fstT (entry D j)) 0) _ _ _ _ _ _
    (diagram_row_at _ _ _ _ (decoded_valid D d i hd) hj) (valid_at D d j hd hj).andE₂).eqTrans ?_
  refine Prf.eqSymm ((scalar_column_at _ _ _ _).eqTrans ?_)
  ipra_congr (scalarDet (scalarTable (var 0) (var 1) (var 2) (var 3)) (var 2) : PTm 4)
    with [e.fstE,.eqRefl b,e.sndE,.eqRefl z] using [subst_scalarDet,subst_scalarTable]

#print axioms retained_at
#print axioms right_specialization

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
