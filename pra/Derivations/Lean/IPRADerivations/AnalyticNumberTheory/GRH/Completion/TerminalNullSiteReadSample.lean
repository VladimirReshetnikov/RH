import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudgetRecords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionRecord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateBand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearNetwork

/-! The actual replay vector for one canonical site samples the Gaussian source
at the power prescribed by its spacing. Both inputs remain free. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realize_congr {p F H z d d' A A' x x' : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ d') (ha : Γ ⊢[PRAAx] A ≐ A') (hx : Γ ⊢[PRAAx] x ≐ x')
    (h : Γ ⊢[PRAAx] realizes p F H z d A x) :
    Γ ⊢[PRAAx] realizes p F H z d' A' x' := by
  ipra_eqSubsts (realizes (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Fm PTm 7)
    with [.eqRefl p,.eqRefl F,.eqRefl H,.eqRefl z,hd,ha,hx] from h

variable (a : FamilyNetwork n)

def unitInput (b : PTm n) := ReplayLinear.unitTable a.degree (MinorSubst.volume a.Q b a.m)

def canonical (s : PTm n) :=
  let f := a.family s
  f.diagram ≐ cellDiagram f.shape f.rank f.level

theorem site_sample (E V G C b s H d z t : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hs : Γ ⊢[PRAAx] lt s a.Q) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (label : Γ ⊢[PRAAx] canonical a s) (valid : Γ ⊢[PRAAx] (a.family s).valid)
    (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m) :
    let T := records a.records E V G C a.m a.Q b
    let D := count a.records s
    let W := siteWeight a.p a.J a.spacing s
    let X := active T a.records a.Q (succ d) (visibleNat z)
    let Y := siteVectors a H T b (inputs a H b (unitInput a b) d z)
    Γ ⊢[PRAAx] realizes a.p a.degree H t (traceHeightSum (entry V s) D D * budget a s)
      (entry Y s) (MinorSite.value (entry X s) (diagram a.records s) (radix a.records s) D
        (visibleNat (pw t W))) := by
  intro T D W X Y
  have ctx := record_context a.records E V G C a.m a.Q b s shape ok hs
  have h := canonical_site_rows a E V G C b s shape hs label valid limited hb
  have eq := (record_fields a.records E V G C a.m a.Q b s hs).andE₂.andE₂
  have size : Γ ⊢[PRAAx] lt (traceHeightSum (vField (entry T s)) D D * budget a s) a.degree := by
    ipra_rw [eq] using [subst_traceHeightSum]
    exact height_budget_lt a E V G C b s hp hs shape
  have raw := realize_raw a.p a.degree a.S H a.Q b a.m d z a.directions _ _ _ W
    (entry E s) (radix a.records s) t (budget a s) hp ctx.andE₁ ctx.andE₂
    (budget_lt a s hp hs) size h
  have e := record_value a.records E V G C a.m a.Q b s (succ d) (visibleNat z)
    (visibleNat (pw t W)) shape ok hs
  have read := raw_sites_at a.p a.degree a.S H a.directions (unitValues a.p a.degree H a.Q b a.m d z)
    b a.m T a.records a.Q s hs
  have height : Γ ⊢[PRAAx] traceHeightSum (vField (entry T s)) D D ≐ traceHeightSum (entry V s) D D := by
    ipra_rw [eq] using [subst_traceHeightSum]
  exact realize_congr (congrMul height (.eqRefl _)) read.eqSymm e.eqSymm raw

#print axioms realize_congr
#print axioms site_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
