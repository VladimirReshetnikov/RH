import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteRightMatch

/-! At a retained ordinal, the original rectangular summand has exactly the action weight and the native polynomial. -/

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
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial filling_polynomial_value)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (qmul evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_summand (X E b m Q N z S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    let D := prefixDiagram E m S V r
    let F := entry (increasingPolynomials D r) i
    Γ ⊢[PRAAx] inst2 MinorSubst.pairedBody i
      (MinorSubst.pairedData X (siteValues E b m Q z) m S V r) ≐
      qmul (weight (prefixActions X m S V r) D r i) (evaluate (fillingPolynomial F b r) z) :=
  (MinorSubst.paired_at _ _ _ _ _ _ _).eqTrans
    (qmul_congr (prefix_left X E m S V r i hi).eqSymm
      ((prefix_right E b m Q N z S V r i layout fits hi).eqTrans
        (filling_polynomial_value _ _ _ _).eqSymm))

#print axioms prefix_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
