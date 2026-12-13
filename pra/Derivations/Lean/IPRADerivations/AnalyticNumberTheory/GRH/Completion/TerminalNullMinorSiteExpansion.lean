import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSummand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteGrid

/-! Factor the exact action grid through the complete list of retained increasing source polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount compactActionData subst_compactActionData)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalarData subst_scalarData scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow agreement_at)
open GaussianTranslatedNonconstant (recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_at (X D b d L H i j : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    Γ ⊢[PRAAx] value (entry X i) D b d (gridPoint j) ≐ scalarDot (weights X D d L)
      (fillingGrid (increasingPolynomials D d) b d (retainedFillingCount D d) H)
      (retainedFillingCount D d) i j := by
  refine (MinorSubst.compact_action _ _ (action_valid _ _ _ _ _ hd)).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_index_congr MinorSubst.compactBody
    (action_count _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hu] with [hd,hi,hj] using [subst_fillingValid,subst_compactActionData,subst_action,
    subst_entry,subst_gridPoint,subst_scalarData,subst_weights,subst_fillingGrid,
    subst_increasingPolynomials,subst_retainedFillingCount]
  refine (summand _ _ _ _ _ _ hd hu).eqTrans ?_
  exact (qmul_congr (weight_at _ _ _ _ _ _ hi hu).eqSymm
    (filling_grid_at _ _ _ _ _ _ _ hu hj).eqSymm).eqTrans (scalar_body_at _ _ _ _ _).eqSymm

theorem grid_expansion (X D b d L H : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let R := retainedFillingCount D d
    Γ ⊢[PRAAx] coefficientAgreement (grid X D b d L H)
      (rightMap (weights X D d L) (fillingGrid (increasingPolynomials D d) b d R H)
        L R (succ H)) L (succ H) := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hd] using [subst_fillingValid,subst_grid,subst_rightMap,
    subst_weights,subst_fillingGrid,subst_increasingPolynomials,subst_retainedFillingCount]
  exact recode_congr ((grid_at _ _ _ _ _ _ _ _ hi hj).eqTrans
    ((value_at _ _ _ _ _ _ _ _ hd hi hj).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))

#print axioms value_at
#print axioms grid_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
