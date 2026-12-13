import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSource

/-! The literal minor grid factors without padding or reindexing the source family. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open MinorSubst (powerSites subst_powerSites minorProd subst_minorProd wordCount subst_wordCount
  family subst_family)
open MinorSite (siteValues subst_siteValues)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid subst_fillingValid)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorSubst (paired_at minor_prod_eq_sum subst_pairedData pairing subst_pairing pairing_at)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)
open GaussianTranslatedNonconstant (recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_value (D E b c Q N m S V r H K z w : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r)
    (hz : Γ ⊢[PRAAx] lt z (succ H)) (hw : Γ ⊢[PRAAx] lt w (succ K)) :
    let R := retainedFillingCount D r
    Γ ⊢[PRAAx] point E b c Q N m S V r z w ≐
      scalarDot (transpose (leftSamples D b N m S V r H) R (succ H)) (rightSamples D c r K) R z w := by
  refine (minor_prod_eq_sum _ _ _ _ _ _ (fits _ _ _ _ _ _ h hd)).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_index_congr MinorSubst.pairedBody
    (count_match _ _ _ _ _ _ h).eqSymm (.eqRefl _)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [layout,h,hd,hz,hw] using [subst_slotLayout,subst_matchesDiagram,subst_fillingValid,
    subst_retainedFillingCount,subst_pairedData,subst_powerSites,subst_siteValues,subst_gridPoint,
    subst_scalarData,subst_transpose,subst_leftSamples,subst_rightSamples]
  refine (paired_at _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans (qmul_congr ?_ ?_) (scalar_body_at _ _ _ _ _).eqSymm
  · exact (left_at _ _ _ _ _ _ _ _ _ _ _ _ layout h hd hz hi).eqTrans
      (transpose_lookup _ _ _ _ _ hz hi).eqSymm
  · exact right_at _ _ _ _ _ _ _ _ _ _ _ _ layout h hd hw hi

theorem grid_factor (D E b c Q N m S V r H K : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r) :
    Γ ⊢[PRAAx] coefficientAgreement (grid E b c Q N m S V r H K)
      (MinorSubst.pairing (leftSamples D b N m S V r H) (rightSamples D c r K)
        (retainedFillingCount D r) (succ H) (succ K)) (succ H) (succ K) := by
  unfold coefficientAgreement equalRow
  ipra_enter [hz,hw] with [layout,h,hd] using [subst_slotLayout,subst_matchesDiagram,subst_fillingValid,
    subst_retainedFillingCount,subst_grid,MinorSubst.subst_pairing,subst_leftSamples,subst_rightSamples]
  exact recode_congr ((grid_at _ _ _ _ _ _ _ _ _ _ _ _ _ hz hw).eqTrans
    ((point_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ layout h hd hz hw).eqTrans
      (MinorSubst.pairing_at _ _ _ _ _ _ _ hz hw).eqSymm))

#print axioms point_value
#print axioms grid_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
