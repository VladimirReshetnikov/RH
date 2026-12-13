import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadCells

/-! Every entry of a replay block realizes the corresponding entry of
the transpose of its selected Gaussian minor at the weighted site argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (unitDirections unitValues labelsBounded unitData subst_unitData unitBody unitSum unit_body_at)
open MinorSubst (powerSites subst_powerSites)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorSubst (minorMatrix subst_minorMatrix minor_cell)
open MinorSite (siteValues subst_siteValues)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem action_cells (p F S H Q b m d z Y s V W E r t B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (slot : Γ ⊢[PRAAx] slotRecord Q b s V)
    (fit : Γ ⊢[PRAAx] le (sndT V) m) (room : Γ ⊢[PRAAx] lt B F)
    (rows : Γ ⊢[PRAAx] labeledRows F m Y (sndT V) B W (entry E s) r) :
    let R := ReplaySource.block p F S H Y (unitValues p F H Q b m d z) b m s (fstT V) (sndT V)
    let A := entry (powerSites (succ d) (visibleNat z) Q b m) s
    let L := entry (siteValues E r m Q (visibleNat (pw t W))) s
    let T := transpose (minorMatrix A L m V) (sndT V) (sndT V)
    Γ ⊢[PRAAx] cells p F H t B R T (sndT V) := by
  dsimp only
  unfold cells row
  ipra_enter [hk,hj] with [hp,slot,fit,room,rows] using [subst_prime,subst_slotRecord,
    subst_labeledRows,subst_entry,subst_cell,subst_realizes,ReplaySource.subst_block,
    ReplayLinear.subst_unitValues,subst_transpose,subst_minorMatrix,subst_powerSites,
    subst_siteValues,subst_visibleNat]
  exact realize_action_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp slot fit room rows hk hj

#print axioms action_cells

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
