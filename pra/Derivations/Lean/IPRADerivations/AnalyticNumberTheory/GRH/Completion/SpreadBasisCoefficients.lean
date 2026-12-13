import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIndependent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramMarking

/-! The expansion certificate also certifies the marked polynomial
coefficients as a spanning family. Use the very same horizon and
marking count as the filling search. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon subst_coefficientTable subst_commonHorizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearch)
open TerminalIntegralCoefficientCertificate (diagram_marked_rank)
open SourceCoefficientReductionSearch (searchResult)
open TerminalReferenceGram (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (D d : PTm n)

def marked := diagramPolynomials D (fstT (diagramMarkingSearch D d)) d (count D d)
def horizon := commonHorizon (increasingPolynomials D d) (marked D d) (diagramRadix D d) d
  (retainedFillingCount D d) (count D d)
def width := succ (horizon D d)
def coefficients := coefficientTable (marked D d) (diagramRadix D d) d (count D d) (horizon D d)

ipra_subst marked [subst_diagramPolynomials,diagramMarkingSearch,subst_count]
ipra_subst horizon [subst_commonHorizon,subst_increasingPolynomials,subst_marked,
  subst_diagramRadix,subst_retainedFillingCount,subst_count]
ipra_subst width [subst_horizon]
ipra_subst coefficients [subst_coefficientTable,subst_marked,subst_diagramRadix,subst_count,subst_horizon]

theorem coefficient_span (hs : Γ ⊢[PRAAx] searchResult D d) :
    let k := count D d
    let w := width D d
    Γ ⊢[PRAAx] rank (transpose (coefficients D d) k w) w k ≐ k :=
  diagram_marked_rank _ _ _ _ _ _ _ hs.andE₂.andE₂

#print axioms coefficient_span

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
