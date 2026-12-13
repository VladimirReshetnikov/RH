import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadStableRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadHigh

/-! The actual unit replay has the same residues at every common lower precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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
open MinorAxis (setup sField vField)
open MinorSite (count radix diagram)
open MinorSource (records active)
open ReplayLabel (budget budget_lt height_budget_lt canonical_site_rows)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceEvaluation (siteVectors raw_sites_at)
open ReplayLinear (inputs unitTable)
open MinorLift (bound)
open VectorGrid (depth depth_lower)
open SourceEvaluation (interpolation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

theorem stable_site (k H K E V G C b s d z : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hH : Γ ⊢[PRAAx] le k (succ H)) (hK : Γ ⊢[PRAAx] le k (succ K))
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (label : Γ ⊢[PRAAx] canonical a s) (valid : Γ ⊢[PRAAx] (a.family s).valid)
    (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m) :
    let T := records a.records E V G C a.m a.Q b
    Γ ⊢[PRAAx] same (pw a.p k) a.degree (replayAt a H T b s d z) (replayAt a K T b s d z) := by
  intro T
  let D := count a.records s
  let W := siteWeight a.p a.J a.spacing s
  have ctx := record_context a.records E V G C a.m a.Q b s shape ok hs
  have h := canonical_site_rows a E V G C b s shape hs label valid limited hb
  have eq := (record_fields a.records E V G C a.m a.Q b s hs).andE₂.andE₂
  have size : Γ ⊢[PRAAx] lt (traceHeightSum (vField (entry T s)) D D * budget a s) a.degree := by
    ipra_rw [eq] using [subst_traceHeightSum]
    exact height_budget_lt a E V G C b s hp hs shape
  have raw := stable_raw a.p k a.degree a.S H K a.Q b a.m d z a.directions _ _ _ W
    (entry E s) (radix a.records s) (budget a s) hp hH hK ctx.andE₁ ctx.andE₂
    (budget_lt a s hp hs) size h
  have atHeight := fun L => raw_sites_at a.p a.degree a.S L a.directions
    (unitValues a.p a.degree L a.Q b a.m d z) b a.m T a.records a.Q s hs
  unfold replayAt siteVectors inputs unitInput
  ipra_rw [atHeight H,atHeight K] using [subst_same]
  exact raw.andE₂

#print axioms stable_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
