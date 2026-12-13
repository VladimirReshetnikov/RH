import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteMarked

/-! The complete source-family statements as closed iPRA derivations. -/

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
open TerminalFillingGridReverse (gridExpansion)
open TerminalFillingDiagramGrid (markedFullRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem basis_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (let a : Family 6 := ⟨var 0,var 1,var 2,var 3,var 4,var 5⟩
     a.valid ⟶ markedFullRank a.diagram a.marking a.radix a.count a.size ⋏
       gridExpansion a.basisScalars (diagramPolynomials a.diagram a.marking a.count a.size)
         (increasingPolynomials a.diagram a.count) a.radix a.count a.size a.retained) := by
  let a : Family 6 := ⟨var 0,var 1,var 2,var 3,var 4,var 5⟩
  exact closeUniv 6 (.impI (.andI (marked_rank a Prf.hyp0) (source_grid_expansion a Prf.hyp0)))

theorem projection_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (let a : Family 8 := ⟨var 0,var 1,var 2,var 3,var 4,var 5⟩
     let X := var 6
     let L := var 7
     a.valid ⟶ coefficientAgreement (coefficients a X L)
       (rightMap (projected a X L) a.coefficients L a.size a.extent) L a.extent ⋏
       coefficientAgreement (projected a X L)
         (fillingCoordinates (coefficients a X L) a.coefficients L a.size a.extent) L a.size) := by
  let a : Family 8 := ⟨var 0,var 1,var 2,var 3,var 4,var 5⟩
  exact closeUniv 8 (.impI (.andI (source_expansion a _ _ Prf.hyp0) (source_projection a _ _ Prf.hyp0)))

#print axioms basis_closed
#print axioms projection_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
