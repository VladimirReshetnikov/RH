import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudgetColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsShape

/-! Carry ordinary evaluation across the full product of replayed minors at one site. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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

theorem realize_raw (p F S H Q b m d z U R V D W E r t B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (layout : Γ ⊢[PRAAx] slotLayout Q b R V D)
    (fit : Γ ⊢[PRAAx] fitsSource m V D) (room : Γ ⊢[PRAAx] lt B F)
    (size : Γ ⊢[PRAAx] lt (traceHeightSum V D D * B) F)
    (rows : Γ ⊢[PRAAx] siteRows F m U B W E r D R V) :
    Γ ⊢[PRAAx] realizes p F H t (traceHeightSum V D D * B)
      (rawProduct p F S H U (unitValues p F H Q b m d z) b m R V D)
      (minorProd (powerSites (succ d) (visibleNat z) Q b m)
        (siteValues E r m Q (visibleNat (pw t W))) m R V D) := by
  ipra_rw [← height_sum V B D] using [subst_realizes]
  refine realize_fold rawBody minorProductBody weight _ _ _ _ _ _ _ _ _ hp
    (lt_congr (height_sum _ _ _).eqSymm (.eqRefl _) size) ?_
  ipra_enter [hj] with [hp,layout,fit,room,size,rows] using [subst_slotLayout,subst_fitsSource,
    subst_siteRows,subst_traceHeightSum,subst_rawData,subst_actionData,subst_unitValues,
    subst_powerSites,subst_siteValues,subst_prime,subst_visibleNat]
  ipra_scope j sh Δ shifting [p,F,S,H,Q,b,m,d,z,U,R,V,D,W,E,r,t,B]
  have slot := MinorSubst.layout_at _ _ _ _ _ _ layout hj
  have fits := MinorSubst.fits_at _ _ _ _ fit hj
  have data := site_rows_at _ _ _ _ _ _ _ _ _ _ _ rows hj
  ipra_rw [weight_at,raw_body_at,minor_product_at] using [subst_realizes]
  exact realize_block p' F' S' H' Q' b' m' d' z' U' _ _ W' E' r' t' B'
    hp slot fits room (height_lt _ _ _ _ _ size hj) data

#print axioms realize_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
