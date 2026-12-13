import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteForward

/-! The actual action equals its expansion in the marked source grid at all interpolation nodes. -/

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
open TerminalFillingGridReverse (gridExpansion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem marked_expansion (a : Family n) (X L K : PTm n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] coefficientAgreement (grid X a.diagram a.radix a.count L K)
      (rightMap (projected a X L)
        (fillingGrid (diagramPolynomials a.diagram a.marking a.count a.size) a.radix a.count a.size K)
        L a.size (succ K)) L (succ K) :=
  change_basis _ _ _ _ _ _ _ _ _ (grid_expansion X _ _ _ L K ok.andE₂.andE₁)
    (MinorSubst.reverse_agreement _ _ _ _ (source_grid a K ok))

theorem marked_value (a : Family n) (X L K i j : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j (succ K)) :
    Γ ⊢[PRAAx] GaussianTranslatedNonconstant.recode
        (value (entry X i) a.diagram a.radix a.count (gridPoint j)) ≐
      GaussianTranslatedNonconstant.recode (scalarDot (projected a X L)
        (fillingGrid (diagramPolynomials a.diagram a.marking a.count a.size) a.radix a.count a.size K)
        a.size i j) :=
  (recode_congr (grid_at _ _ _ _ _ _ _ _ hi hj).eqSymm).eqTrans
    ((agreement_at _ _ _ _ _ _ (marked_expansion a X L K ok) hi hj).eqTrans
      (recode_congr (right_map_cell _ _ _ _ _ _ _ hi hj)))

#print axioms marked_expansion
#print axioms marked_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
