import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisPiece

/-! The native increasing polynomial of the diagram supplies the right factor at its retained ordinal. -/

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

theorem match_right (D E b m Q N z S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] rightValue (siteValues E b m Q z) m S V r i ≐
      TerminalFillingPolynomialProduct.fillingValue (entry (increasingPolynomials D r) i) b r z := by
  refine GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [layout,h,hd,hi] using [subst_wordCount,subst_choiceData,subst_fillingRadix,
    subst_retainedFillingWord,subst_records,subst_siteValues,subst_slotLayout,subst_matchesDiagram,
    subst_fillingValid,subst_pairT,subst_entry,subst_increasingPolynomials]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  refine (right_piece_at _ _ _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (match_right_piece _ _ _ _ _ _ _ _ _ _ _ h hd hi hj
    (MinorSubst.layout_at _ _ _ _ _ _ layout hj).andE₁).eqSymm.eqTrans
    (right_specialization _ _ _ _ _ _ hd (index_match _ _ _ _ _ _ _ h hi) hj)

#print axioms match_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
