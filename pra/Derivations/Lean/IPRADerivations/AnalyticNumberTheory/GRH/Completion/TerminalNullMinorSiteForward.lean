import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePowers

/-! Send a retained-to-marked coefficient identity to every grid, including the opposite common horizon. -/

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
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable commonHorizon)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingGridReverse (gridExpansion subst_horizonBound)
open private horizonBound bound_at common_bound_left common_bound_right from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grid_from_coefficients (F b d R H K : PTm n) (h : Γ ⊢[PRAAx] horizonBound F b d R H) :
    Γ ⊢[PRAAx] coefficientAgreement (fillingGrid F b d R K)
      (rightMap (coefficientTable F b d R H) (powers H K) R (succ H) (succ K)) R (succ K) := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [h] using [subst_horizonBound,subst_fillingGrid,subst_rightMap,
    subst_coefficientTable,subst_powers]
  exact recode_congr ((grid_from_coefficients_at _ _ _ _ _ _ _ _ hi hj
    (bound_at _ _ _ _ _ _ h hi)).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)

theorem grid_of_span (F G b d R T U K : PTm n)
    (h : let H := commonHorizon F G b d R T
         Γ ⊢[PRAAx] coefficientAgreement (coefficientTable F b d R H)
           (rightMap U (coefficientTable G b d T H) R T (succ H)) R (succ H)) :
    Γ ⊢[PRAAx] coefficientAgreement (rightMap U (fillingGrid G b d T K) R T (succ K))
      (fillingGrid F b d R K) R (succ K) := by
  have p := grid_from_coefficients F b d R _ K (common_bound_left (Γ := Γ) F G b d R T)
  have q := grid_from_coefficients G b d T _ K (common_bound_right (Γ := Γ) F G b d R T)
  have e := postcompose _ _ _ _ _ _ _ _ _ h q
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [p,e] using [subst_coefficientAgreement,subst_fillingGrid,subst_rightMap]
  exact (agreement_at _ _ _ _ _ _ e hi hj).eqSymm.eqTrans
    (agreement_at _ _ _ _ _ _ p hi hj).eqSymm

theorem source_grid (a : Family n) (K : PTm n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] coefficientAgreement
      (rightMap a.basisScalars
        (fillingGrid (diagramPolynomials a.diagram a.marking a.count a.size) a.radix a.count a.size K)
        a.retained a.size (succ K))
      (fillingGrid (increasingPolynomials a.diagram a.count) a.radix a.count a.retained K)
      a.retained (succ K) :=
  grid_of_span _ _ _ _ _ _ _ _ (source_span a ok)

theorem source_grid_expansion (a : Family n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] gridExpansion a.basisScalars
      (diagramPolynomials a.diagram a.marking a.count a.size) (increasingPolynomials a.diagram a.count)
      a.radix a.count a.size a.retained :=
  source_grid a _ ok

#print axioms grid_from_coefficients
#print axioms grid_of_span
#print axioms source_grid
#print axioms source_grid_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
