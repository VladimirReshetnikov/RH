import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisRows

/-! Identify the selected determinant without imposing literal equality of selector codes. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open TerminalFillingProductAction (dimension height subst_dimension subst_height fillingValid
  subst_fillingValid valid_at selection_transport sameColumnShape subst_sameColumnShape)
open TerminalFillingMinorAction (selectionIn selection_in_at)
open TerminalFillingMarkedPairedRows (initialColumns subst_initialColumns)
open TerminalFillingDiagramRows (same_shape_at)
open MinorSubst (fitsSource subst_fitsSource shape_at subst_shape)
open MinorSubst (wordCount subst_wordCount selectedRows rows_at)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount retained_count_of_shape)
open TerminalFillingDiagramRows (decodedFilling subst_decodedFilling)
open private decoded_column_of_shape from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramFactors
open MinorSite (siteValues subst_siteValues site_values_at right_specialization rightMatrix subst_rightMatrix)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)
open TerminalFillingDiagramRows (decoded_valid diagram_row_at)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open GaussianRationalTupleExpansion (subst_choiceData)
open TerminalFillingProductAction (subst_fillingRadix subst_retainedFillingWord)
open MinorSubst (rightValue rightPiece right_piece_at subst_records minor_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_matrix (D E b m Q z S V j : PTm n)
    (h : Γ ⊢[PRAAx] columnMatches D E m S V j) (hs : Γ ⊢[PRAAx] lt (entry S j) Q) :
    Γ ⊢[PRAAx] rightMatrix (entry D j) b z ≐ entry (siteValues E b m Q z) (entry S j) := by
  refine Prf.eqTrans ?_ (site_values_at E b m Q z _ hs).eqSymm
  unfold rightMatrix
  ipra_congr (scalarTable (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h.andE₂.andE₂.andE₁,.eqRefl b,h.andE₁,.eqRefl z] using [subst_scalarTable]

theorem match_right_piece (D E b m Q z S V r i j : PTm n)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r)
    (hs : Γ ⊢[PRAAx] lt (entry S j) Q) :
    Γ ⊢[PRAAx] MinorSite.rightMinor D b r z i j ≐ rightPiece (siteValues E b m Q z) m S V r i j := by
  have c := match_at _ _ _ _ _ _ _ h hj
  have p := c.andE₂.andE₁
  have bound := diagram_row_at _ _ _ _ (decoded_valid D r i hd) hj
  refine (selector_det _ _ _ _ _ bound c.andE₂.andE₂.andE₂).eqTrans ?_
  refine minor_congr (right_matrix _ _ _ _ _ _ _ _ _ c hs) (rows_match _ _ _ _ _ _ _ _ h hi hj)
    ?_ c.andE₁ p
  ipra_congr (MinorSubst.initialRows (var 0) : PTm 1) with [p] using [MinorSubst.subst_initialRows]

#print axioms right_matrix
#print axioms match_right_piece

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
