import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisRecovery

/-! Two independent interpolation axes recover every coefficient of the rectangular product.
The right axis uses the retained count and common horizon of the actual source family. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (recoverBoth pairing nativeCoefficients interpolate_pairing transpose_pairing
  list_recovery)
open TerminalWeylCoefficientSplit (coefficientAgreement)
open TerminalFillingPaddedCoefficients (fillingGrid)
open TerminalFillingPolynomialRows (listHorizon commonHorizon coefficientTable)
open private common_bound_left reconstructed_table from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open GaussianRationalRightMapRank (rightMap)
open TerminalWeylCoefficientSplit (fillingCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftFamily (a : Family n) (N m S V : PTm n) :=
  MinorSubst.family false N m S V a.count

def bound (a : Family n) (b N m S V : PTm n) :=
  listHorizon (leftFamily a N m S V) b a.count a.retained

def leftCoefficients (a : Family n) (b N m S V : PTm n) :=
  nativeCoefficients (leftFamily a N m S V) b a.count a.retained

/-- Recover the coefficient matrix directly from the sampled rectangular minor product. -/
def matrix (a : Family n) (E b Q N m S V : PTm n) :=
  let H := bound a b N m S V
  recoverBoth (grid E b a.radix Q N m S V a.count H a.horizon) H a.horizon

/-- Project the target determinant coefficients by the explicit signed source change of basis. -/
def projected (a : Family n) (b N m S V : PTm n) :=
  MinorSubst.pairing (leftCoefficients a b N m S V) a.basisScalars a.retained
    (succ (bound a b N m S V)) a.size

theorem retained_matrix (a : Family n) (E b Q N m S V : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V a.count)
    (ha : Γ ⊢[PRAAx] aligned a.diagram E m S V a.count) (ok : Γ ⊢[PRAAx] a.valid) :
    let L := succ (bound a b N m S V)
    Γ ⊢[PRAAx] coefficientAgreement (matrix a E b Q N m S V)
      (MinorSubst.pairing (leftCoefficients a b N m S V) a.allCoefficients
        a.retained L a.extent) L a.extent :=
  recover_common _ (leftFamily a N m S V) (increasingPolynomials a.diagram a.count)
    (diagramPolynomials a.diagram a.marking a.count a.size) b a.radix a.count a.retained a.size
    (grid_factor _ _ b a.radix _ _ _ _ _ _ _ _ layout (source_match a E m S V ha ok) ok.andE₂.andE₁)

theorem marked_matrix (a : Family n) (E b Q N m S V : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V a.count)
    (ha : Γ ⊢[PRAAx] aligned a.diagram E m S V a.count) (ok : Γ ⊢[PRAAx] a.valid) :
    let L := succ (bound a b N m S V)
    Γ ⊢[PRAAx] coefficientAgreement (matrix a E b Q N m S V)
      (rightMap (projected a b N m S V) a.coefficients L a.size a.extent) L a.extent :=
  MinorSubst.pairing_change_basis _ _ _ _ _ _ _ _ _
    (retained_matrix a E b Q N m S V layout ha ok) (MinorSite.source_span a ok)

theorem projected_matrix (a : Family n) (E b Q N m S V : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V a.count)
    (ha : Γ ⊢[PRAAx] aligned a.diagram E m S V a.count) (ok : Γ ⊢[PRAAx] a.valid) :
    let L := succ (bound a b N m S V)
    Γ ⊢[PRAAx] coefficientAgreement (projected a b N m S V)
      (fillingCoordinates (matrix a E b Q N m S V) a.coefficients L a.size a.extent) L a.size :=
  MinorSubst.coordinate_agreement _ _ _ _ _ _ (MinorSite.source_rank a ok)
    (marked_matrix a E b Q N m S V layout ha ok)

#print axioms retained_matrix
#print axioms marked_matrix
#print axioms projected_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
