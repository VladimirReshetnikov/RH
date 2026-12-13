import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteTwinCell

/-! Compare all cells of the same replay block at two lift precisions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

theorem stable_action_cells (p k F S H K Q b m d z Y s V W E r B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le k (succ H)) (hK : Γ ⊢[PRAAx] le k (succ K))
    (slot : Γ ⊢[PRAAx] slotRecord Q b s V)
    (fit : Γ ⊢[PRAAx] le (sndT V) m) (room : Γ ⊢[PRAAx] lt B F)
    (rows : Γ ⊢[PRAAx] labeledRows F m Y (sndT V) B W (entry E s) r) :
    let R := ReplaySource.block p F S H Y (unitValues p F H Q b m d z) b m s (fstT V) (sndT V)
    let T := ReplaySource.block p F S K Y (unitValues p F K Q b m d z) b m s (fstT V) (sndT V)
    Γ ⊢[PRAAx] stableCells (pw p k) F B R T (sndT V) := by
  dsimp only
  unfold stableCells stableRow
  ipra_enter [hi,hj] with [hp,hH,hK,slot,fit,room,rows] using [subst_prime,subst_slotRecord,
    subst_labeledRows,subst_entry,GaussianPolynomialDeterminantTerms.subst_cell,subst_stable,
    ReplaySource.subst_block,subst_unitValues]
  let up (t : PTm n) := Syn.shift (Syn.shift t)
  have a := action_cells (up p) (up F) (up S) (up H) (up Q) (up b) (up m) (up d) (up z)
    (up Y) (up s) (up V) (up W) (up E) (up r) zero (up B) hp slot fit room rows
  exact .andI (cell_at _ _ _ _ _ _ _ _ _ _ a hi hj).andE₁
    (same_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hH hK slot room rows hi hj)

#print axioms stable_action_cells

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
