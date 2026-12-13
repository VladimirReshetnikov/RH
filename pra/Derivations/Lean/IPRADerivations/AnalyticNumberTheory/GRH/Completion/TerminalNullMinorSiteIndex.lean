import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteRectangular

/-! Count and decode the prefix action using exactly the same increasing ordinals as the rectangular product. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_shape_at (E m S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] sndT (entry (prefixDiagram E m S V r) j) ≐ pairT m (sndT (entry V j)) :=
  (congrSnd (prefix_at _ _ _ _ _ _ hj)).eqTrans (snd_pair _ _)

theorem prefix_shape (E m S V r : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (MinorSubst.shape m V r) (prefixDiagram E m S V r) r := by
  unfold sameColumnShape MinorSubst.shape
  ipra_enter [hj] using [subst_records,subst_prefixDiagram]
  ipra_scope j sh Δ shifting [E,m,S,V,r]
  have e := MinorSubst.shape_at zero zero m' zero V' r' j hj
  have f := prefix_shape_at E' m' S' V' r' j hj
  exact .andI (e.fstE.eqTrans f.fstE.eqSymm) (e.sndE.eqTrans f.sndE.eqSymm)

theorem prefix_count (E m S V r : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount (prefixDiagram E m S V r) r ≐ wordCount m V r :=
  (retained_count_of_shape _ _ _ (prefix_shape E m S V r)).eqSymm

theorem prefix_rows (E m S V r i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordCount m V r))
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (decodedFilling (prefixDiagram E m S V r) r i) j ≐
      selectedRows m V r i j :=
  (decoded_column_of_shape _ _ _ _ _ (prefix_shape E m S V r) hi hj).eqSymm.eqTrans
    (rows_at zero zero m zero V r i j hi hj)

#print axioms prefix_shape_at
#print axioms prefix_shape
#print axioms prefix_count
#print axioms prefix_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
