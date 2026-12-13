import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteContraction

/-! Obtain the true source coefficient expansion at its own common horizon by interpolating the action grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianTranslatedNonconstant (recode_congr)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow agreement_at dot_agreement)
open private right_dot_agreement common_bound_left reconstructed_table from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingPaddedCoefficients (fillingGrid interpolationMatrix)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalWeylCoefficientSplit (fillingCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (a : Family n) (X L : PTm n) :=
  MinorSubst.recover (grid X a.diagram a.radix a.count L a.horizon) L a.horizon

def projected (a : Family n) (X L : PTm n) :=
  rightMap (weights X a.diagram a.count L) a.basisScalars L a.retained a.size

theorem retained_coefficients (a : Family n) (X L : PTm n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] coefficientAgreement (coefficients a X L)
      (rightMap (weights X a.diagram a.count L) a.allCoefficients L a.retained a.extent)
      L a.extent := by
  have h := grid_expansion X a.diagram a.radix a.count L a.horizon ok.andE₂.andE₁
  have p := common_bound_left (Γ := Γ) (increasingPolynomials a.diagram a.count)
    (diagramPolynomials a.diagram a.marking a.count a.size) a.radix a.count a.retained a.size
  exact postcompose _ _ _ (interpolationMatrix a.horizon) _ _ _ _ _ h
    (reconstructed_table _ _ _ _ _ p)

theorem source_expansion (a : Family n) (X L : PTm n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] coefficientAgreement (coefficients a X L)
      (rightMap (projected a X L) a.coefficients L a.size a.extent) L a.extent :=
  change_basis _ _ _ _ _ _ _ _ _ (retained_coefficients a X L ok) (source_span a ok)

theorem source_projection (a : Family n) (X L : PTm n) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] coefficientAgreement (projected a X L)
      (fillingCoordinates (coefficients a X L) a.coefficients L a.size a.extent) L a.size :=
  MinorSubst.coordinate_agreement _ _ _ _ _ _ (source_rank a ok) (source_expansion a X L ok)

#print axioms retained_coefficients
#print axioms source_expansion
#print axioms source_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
