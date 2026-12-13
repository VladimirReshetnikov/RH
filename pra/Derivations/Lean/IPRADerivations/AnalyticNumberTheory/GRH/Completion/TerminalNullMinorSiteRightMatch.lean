import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLeftMatch

/-! Identify the rectangular right product with the actual increasing source polynomial at the same retained index. -/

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
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_right_piece (E b m Q z S V r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) (hj : Γ ⊢[PRAAx] lt j r)
    (hs : Γ ⊢[PRAAx] lt (entry S j) Q) :
    Γ ⊢[PRAAx] rightMinor (prefixDiagram E m S V r) b r z i j ≐
      MinorSubst.rightPiece (siteValues E b m Q z) m S V r i j := by
  have h := prefix_shape_at E m S V r j hj
  have e : Γ ⊢[PRAAx] rightMatrix (entry (prefixDiagram E m S V r) j) b z ≐
      entry (siteValues E b m Q z) (entry S j) := by
    refine Prf.eqTrans ?_ (site_values_at E b m Q z _ hs).eqSymm
    unfold rightMatrix dimension
    ipra_congr (scalarTable (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [prefix_selection E m S V r j 0 hj,.eqRefl b,h.fstE,.eqRefl z] using [subst_scalarTable]
  exact MinorSubst.minor_congr e (prefix_rows _ _ _ _ _ _ _ hi hj)
    (prefix_selection E m S V r j 3 hj) h.fstE h.sndE

theorem prefix_valid (E m S V r : PTm n) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] TerminalFillingProductAction.fillingValid (prefixDiagram E m S V r) r := by
  unfold TerminalFillingProductAction.fillingValid
  ipra_enter [hj] with [fits] using [subst_fitsSource,subst_prefixDiagram]
  ipra_scope j sh Δ shifting [E,m,S,V,r]
  have h := prefix_shape_at E' m' S' V' r' j hj
  have ok := MinorSubst.initial_in _ _ (MinorSubst.fits_at _ _ _ _ fits hj)
  exact .andI (TerminalFillingProductAction.selection_transport
    (prefix_selection E' m' S' V' r' j 2 hj) h.sndE h.fstE ok)
    (TerminalFillingProductAction.selection_transport
      (prefix_selection E' m' S' V' r' j 3 hj) h.sndE h.fstE ok)

theorem prefix_right (E b m Q N z S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] rightValue (siteValues E b m Q z) m S V r i ≐
      TerminalFillingPolynomialProduct.fillingValue
        (entry (increasingPolynomials (prefixDiagram E m S V r) r) i) b r z := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [layout,fits,hi] using [subst_wordCount,subst_choiceData,subst_fillingRadix,
    subst_retainedFillingWord,subst_records,subst_siteValues,subst_slotLayout,subst_fitsSource,
    subst_pairT,subst_entry,subst_increasingPolynomials,subst_prefixDiagram]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  ipra_scope j sh Δ shifting [E,b,m,Q,z,S,V,r,i]
  have h := lt_congr (.eqRefl i') (prefix_count E' m' S' V' r').eqSymm hi
  refine (right_piece_at _ _ _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (prefix_right_piece E' b' m' Q' z' S' V' r' i' j hi hj
    (MinorSubst.layout_at _ _ _ _ _ _ layout hj).andE₁).eqSymm.eqTrans
      (right_specialization _ _ _ _ _ _ (prefix_valid _ _ _ _ _ fits) h hj)

#print axioms prefix_right_piece
#print axioms prefix_valid
#print axioms prefix_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
