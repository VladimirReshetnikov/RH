import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisData

/-! The full direction product is its direction factor times the sum over source polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorSubst (wordCount subst_wordCount fitsSource subst_fitsSource pairedData subst_pairedData
  minorProd minor_prod_eq_sum fillingValue assignment factorProduct column_det_product_subst)
open MinorSite (prefixDiagram subst_prefixDiagram prefixActions subst_prefixActions
  siteValues subst_siteValues weight subst_weight prefix_summand)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_sum (X E b m Q N z S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] minorProd X (siteValues E b m Q z) m S V r ≐
      sum (prefixActions X m S V r) (prefixDiagram E m S V r) b z r (wordCount m V r) := by
  refine (minor_prod_eq_sum _ _ _ _ _ _ fits).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [layout,fits] using [subst_slotLayout,subst_fitsSource,subst_wordCount,
    subst_pairedData,subst_siteValues,subst_parameters,subst_prefixActions,subst_prefixDiagram]
  ipra_scope i sh Δ shifting [X,E,b,m,z,S,V,r]
  exact (prefix_summand X' E' b' m' _ _ z' S' V' r' i layout fits hi).eqTrans
    (term_at (prefixActions X' m' S' V' r') (prefixDiagram E' m' S' V' r') b' z' r' i).eqSymm

theorem direction_sum (X E b G C m Q N z S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] MinorSubst.fillingValue (MinorSubst.assignment X (siteValues E b m Q z) G C m Q N)
      (slotFilling N S V r) r ≐ qmul (factorProduct G C S V r)
        (sum (prefixActions X m S V r) (prefixDiagram E m S V r) b z r (wordCount m V r)) :=
  (column_det_product_subst _ _ _ _ _ _ _ _ _ _ layout).eqTrans
    (qmul_congr (.eqRefl _) (product_sum _ _ _ _ _ _ _ _ _ _ layout fits))

#print axioms product_sum
#print axioms direction_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
