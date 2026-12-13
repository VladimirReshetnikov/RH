import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSelector

/-! Recover the same retained count and the same selected rows when the diagram uses arbitrary left selectors. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_match (D E m S V r : PTm n)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) :
    Γ ⊢[PRAAx] retainedFillingCount D r ≐ wordCount m V r :=
  (retained_count_of_shape _ _ _ (shape_match _ _ _ _ _ _ h)).eqSymm

theorem index_match (D E m S V r i : PTm n)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] lt i (retainedFillingCount D r) :=
  lt_congr (.eqRefl _) (count_match _ _ _ _ _ _ h).eqSymm hi

theorem rows_match (D E m S V r i j : PTm n)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (decodedFilling D r i) j ≐ selectedRows m V r i j :=
  (decoded_column_of_shape _ _ _ _ _ (shape_match _ _ _ _ _ _ h) hi hj).eqSymm.eqTrans
    (rows_at zero zero m zero V r i j hi hj)

#print axioms count_match
#print axioms index_match
#print axioms rows_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
