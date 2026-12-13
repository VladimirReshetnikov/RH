import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstSeparation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose

/-! The replay block has the opposite matrix convention from the Gaussian minor.
Transposing the scalar matrix preserves its determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open GaussianRationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open MinorSubst (powerSites subst_powerSites minorAt subst_minorAt minorProd subst_minorProd
  fitsSource subst_fitsSource actionData subst_actionData minorProductBody minor_product_at)
open MinorSite (siteValues subst_siteValues)
open ReplayLinear (unitValues subst_unitValues)
open ReplaySource (minor subst_minor rawProduct subst_rawProduct rawBody rawData subst_rawData raw_body_at)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum forwardHeightBody full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realize_block (p F S H Q b m d z U s V W E r t B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (slot : Γ ⊢[PRAAx] slotRecord Q b s V)
    (fit : Γ ⊢[PRAAx] le (sndT V) m) (room : Γ ⊢[PRAAx] lt B F)
    (size : Γ ⊢[PRAAx] lt (sndT V * B) F)
    (rows : Γ ⊢[PRAAx] labeledRows F m (entry U s) (sndT V) B W (entry E s) r) :
    Γ ⊢[PRAAx] realizes p F H t (sndT V * B)
      (minor p F S H U (unitValues p F H Q b m d z) b m s V)
      (minorAt (powerSites (succ d) (visibleNat z) Q b m) (siteValues E r m Q (visibleNat (pw t W))) m s V) := by
  have h := action_cells p F S H Q b m d z (entry U s) s V W E r t B hp slot fit room rows
  have a := realize_det p F S H t B _ _ (sndT V) hp size h
  ipra_rw [GaussianScalarDeterminantTranspose.scalar_det_transpose] at a using [subst_realizes]
  exact a

#print axioms realize_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
