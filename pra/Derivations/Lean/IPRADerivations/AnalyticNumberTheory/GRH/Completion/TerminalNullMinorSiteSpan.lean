import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteRank

/-! The signed integer table used by straightening is the intrinsic source projection. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalCertifiedRowRank (rank_of_right_inverse)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SourceCoefficientReductionCertificate (pivot_triangular_of_identity increasingTable
  subst_increasingTable coefficient_table_bounded expansionIdentity markedExpansion)
open SourceCoefficientReductionInverseCap (marked_right_inverse markedInverse subst_markedInverse
  markedTable subst_markedTable markedHorizon subst_markedHorizon)
open SourceCoefficientReductionExpansionTable (expansion_product_at expansionTable subst_expansionTable)
open TerminalIntegralCoefficientCertificate (integerTable subst_integerTable)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow agreement_at)
open TerminalFillingDiagramGrid (increasingPolynomials markedFullRank)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open GaussianTranslatedNonconstant (recode_congr)
open SourceCoefficientReductionExpansionTable (tableIntegral subst_tableIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_agreement (M B U R T L : PTm n)
    (hm : Γ ⊢[PRAAx] tableIntegral M R L M)
    (h : Γ ⊢[PRAAx] coefficientAgreement
      (rightMap (rightMap M (integerTable U L T) R L T) B R T L) M R L) :
    Γ ⊢[PRAAx] coefficientAgreement M
      (rightMap (integerTable (expansionTable M U R L T) R T) B R T L) R L := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hm,h] using [subst_tableIntegral,subst_coefficientAgreement,
    subst_rightMap,subst_integerTable,subst_expansionTable]
  exact ((recode_congr (expansion_product_at _ _ _ _ _ _ _ _ _ _ hm hi hj)).eqTrans
    (agreement_at _ _ _ _ _ _ h hi hj)).eqSymm

theorem source_span (a : Family n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] coefficientAgreement a.allCoefficients
      (rightMap a.basisScalars a.coefficients a.retained a.size a.extent) a.retained a.extent :=
  integral_agreement a.allCoefficients a.coefficients
    (markedInverse a.diagram a.marking a.count a.size a.pivots) a.retained a.size a.extent
    (coefficient_table_bounded (increasingPolynomials a.diagram a.count) a.radix a.count
      a.retained a.horizon) (a.changes_basis ok)

theorem source_coordinates (a : Family n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] coefficientAgreement a.basisScalars
      (TerminalWeylCoefficientSplit.fillingCoordinates a.allCoefficients a.coefficients
        a.retained a.size a.extent) a.retained a.size :=
  MinorSubst.coordinate_agreement _ _ _ _ _ _ (source_rank a ok) (source_span a ok)

#print axioms integral_agreement
#print axioms source_span
#print axioms source_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
