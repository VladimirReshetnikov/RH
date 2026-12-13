import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStraightProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank

/-! Source validity supplies full row rank at the exact horizon of the source family. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_rank (a : Family n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] rank (transpose a.coefficients a.size a.extent) a.extent a.size ≐ a.size := by
  have ht := pivot_triangular_of_identity (diagramPolynomials a.diagram a.marking a.count a.size)
    a.radix a.count a.size a.horizon a.pivots (a.table_identity ok)
  have inv := marked_right_inverse a.diagram a.marking a.count a.size a.pivots ht
  exact rank_of_right_inverse _ _ _ _ inv.andE₂

theorem marked_rank (a : Family n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] markedFullRank a.diagram a.marking a.radix a.count a.size :=
  source_rank a ok

#print axioms source_rank
#print axioms marked_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
