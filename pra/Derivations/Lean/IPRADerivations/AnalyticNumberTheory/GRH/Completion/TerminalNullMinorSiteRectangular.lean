import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteRecord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteDetection

/-! The prefix action gives the earlier rectangular substitution, including its direction determinant factors. -/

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
open TerminalFillingProductAction (subst_columnProductMinor)
open private productMinorBody columnProductMinor from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_record_at (A B j : PTm n) (h : Γ ⊢[PRAAx] entry A j ≐ entry B j) :
    Γ ⊢[PRAAx] inst2 productMinorBody j A ≐ inst2 productMinorBody j B := by
  simp only [inst2,productMinorBody,subst_columnProductMinor,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (columnProductMinor (var 0) : PTm 1) with [h] using [subst_columnProductMinor]

theorem value_eq_minor_product (X E b m Q N z S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] value (prefixActions X m S V r) (prefixDiagram E m S V r) b r z ≐
      minorProd X (siteValues E b m Q z) m S V r := by
  refine Prf.eqTrans ?_ (compiled_product _ _ _ _ _ _ fits)
  refine GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [layout] using [subst_slotLayout,subst_action,subst_prefixActions,
    subst_prefixDiagram,subst_records,subst_siteValues]
  exact product_record_at _ _ _ (prefix_record_at _ _ _ _ _ _ _ _ _ _ hj
    (MinorSubst.layout_at _ _ _ _ _ _ layout hj).andE₁)

theorem direction_action (X E b G C m Q N z S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] MinorSubst.fillingValue (MinorSubst.assignment X (siteValues E b m Q z) G C m Q N)
      (slotFilling N S V r) r ≐ qmul (MinorSubst.factorProduct G C S V r)
        (value (prefixActions X m S V r) (prefixDiagram E m S V r) b r z) :=
  (MinorSubst.column_det_product_subst _ _ _ _ _ _ _ _ _ _ layout).eqTrans
    (qmul_congr (.eqRefl _) (value_eq_minor_product _ _ _ _ _ _ _ _ _ _ layout fits).eqSymm)

#print axioms product_record_at
#print axioms value_eq_minor_product
#print axioms direction_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
