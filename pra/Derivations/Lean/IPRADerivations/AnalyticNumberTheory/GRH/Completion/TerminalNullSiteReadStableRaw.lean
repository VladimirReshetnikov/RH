import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadStableCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadRaw

/-! Transport a whole product of the replayed minors to a different lift precision. -/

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

theorem stable_block (p k F S H K Q b m d z U s V W E r B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le k (succ H)) (hK : Γ ⊢[PRAAx] le k (succ K))
    (slot : Γ ⊢[PRAAx] slotRecord Q b s V)
    (fit : Γ ⊢[PRAAx] le (sndT V) m) (room : Γ ⊢[PRAAx] lt B F)
    (size : Γ ⊢[PRAAx] lt (sndT V * B) F)
    (rows : Γ ⊢[PRAAx] labeledRows F m (entry U s) (sndT V) B W (entry E s) r) :
    Γ ⊢[PRAAx] stable (pw p k) F (sndT V * B)
      (minor p F S H U (unitValues p F H Q b m d z) b m s V)
      (minor p F S K U (unitValues p F K Q b m d z) b m s V) :=
  stable_det p k F S H K B _ _ _ hp hH hK size
    (stable_action_cells p k F S H K Q b m d z (entry U s) s V W E r B hp hH hK slot fit room rows)

theorem stable_raw (p k F S H K Q b m d z U R V D W E r B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le k (succ H)) (hK : Γ ⊢[PRAAx] le k (succ K))
    (layout : Γ ⊢[PRAAx] slotLayout Q b R V D)
    (fit : Γ ⊢[PRAAx] fitsSource m V D) (room : Γ ⊢[PRAAx] lt B F)
    (size : Γ ⊢[PRAAx] lt (traceHeightSum V D D * B) F)
    (rows : Γ ⊢[PRAAx] siteRows F m U B W E r D R V) :
    Γ ⊢[PRAAx] stable (pw p k) F (traceHeightSum V D D * B)
      (rawProduct p F S H U (unitValues p F H Q b m d z) b m R V D)
      (rawProduct p F S K U (unitValues p F K Q b m d z) b m R V D) := by
  ipra_rw [← height_sum V B D] using [subst_stable]
  refine stable_fold rawBody rawBody weight _ _ _ _ _ _ _ _ _ _ hp hH hK
    (lt_congr (height_sum _ _ _).eqSymm (.eqRefl _) size) ?_
  ipra_enter [hj] with [hp,hH,hK,layout,fit,room,size,rows] using [subst_slotLayout,subst_fitsSource,
    subst_siteRows,subst_traceHeightSum,subst_rawData,subst_unitValues,subst_prime]
  ipra_scope j sh Δ shifting [p,k,F,S,H,K,Q,b,m,d,z,U,R,V,D,W,E,r,B]
  have slot := MinorSubst.layout_at _ _ _ _ _ _ layout hj
  have fits := MinorSubst.fits_at _ _ _ _ fit hj
  have data := site_rows_at _ _ _ _ _ _ _ _ _ _ _ rows hj
  ipra_rw [weight_at,raw_body_at,raw_body_at] using [subst_stable]
  exact stable_block p' k' F' S' H' K' Q' b' m' d' z' U' _ _ W' E' r' B'
    hp hH hK slot fits room (height_lt _ _ _ _ _ size hj) data

#print axioms stable_block
#print axioms stable_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
