import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteIndex

/-! Identify the action weight at each source index with the left factor of the rectangular product. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (initialRows subst_initialRows gathered subst_gathered record subst_record
  records subst_records record_at fitsSource subst_fitsSource compiled_product minorProd)
open TerminalFillingProductAction (dimension height subst_dimension subst_height)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarFields scalar_fields_at)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)
open TerminalFillingDiagramRows (decodedFilling subst_decodedFilling)
open TerminalFillingProductAction (retainedFillingCount retained_count_of_shape sameColumnShape)
open MinorSubst (shape_at wordCount rows_at selectedRows)
open private decoded_column_of_shape from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramFactors
open GaussianRationalTupleExpansion (subst_choiceData)
open GaussianRationalFiniteProduct (product_congr_bounded)
open TerminalFillingProductAction (subst_fillingRadix subst_retainedFillingWord)
open MinorSubst (leftValue rightValue left_piece_at right_piece_at subst_wordCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_selection (E m S V r j : PTm n) (k : Fin 4) (hj : Γ ⊢[PRAAx] lt j r) :
    let I := initialRows (sndT (entry V j))
    Γ ⊢[PRAAx] scalarFields (fstT (entry (prefixDiagram E m S V r) j)) k ≐
      ![entry E (entry S j),zero,I,I] k := by
  refine Prf.eqTrans ?_ (prefix_field E m (entry S j) (entry V j) k)
  ipra_congr (scalarFields (var 0) k : PTm 1) with [congrFst (prefix_at E m S V r j hj)]
    using [subst_scalarFields]

theorem prefix_left (X E m S V r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] weight (prefixActions X m S V r) (prefixDiagram E m S V r) r i ≐
      leftValue X m S V r i := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hi] using [subst_wordCount,subst_choiceData,subst_fillingRadix,
    subst_retainedFillingWord,subst_records,subst_action,subst_prefixActions,subst_prefixDiagram]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  ipra_scope j sh Δ shifting [X,E,m,S,V,r,i]
  have h := prefix_shape_at E' m' S' V' r' j hj
  have h' := lt_congr (.eqRefl i') (prefix_count E' m' S' V' r').eqSymm hi
  refine (left_minor _ _ _ _ _ _ _ h' hj).eqTrans
    (Prf.eqTrans ?_ (left_piece_at _ _ _ _ _ _ _ _ hi hj).eqSymm)
  exact MinorSubst.minor_congr (prefix_actions_at X' _ _ _ _ _ hj)
    (prefix_selection E' m' S' V' r' j 2 hj) (prefix_rows _ _ _ _ _ _ _ hi hj) h.fstE h.sndE

#print axioms prefix_selection
#print axioms prefix_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
