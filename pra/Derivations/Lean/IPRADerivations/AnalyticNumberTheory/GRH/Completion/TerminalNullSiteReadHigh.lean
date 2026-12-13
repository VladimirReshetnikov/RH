import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadRecover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSample

/-! Choose the temporary degree and precision explicitly for the actual replay at one site. -/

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

def sampleWidth (s : PTm n) :=
  let U := bound a.records (retainedBase a.records a.Q) a.degree a.Q
  a.degree + succ (siteWeight a.p a.J a.spacing s * U)

def sampleDepth (k s : PTm n) := depth k (sampleWidth a s) zero

def replayAt (H T b s d z : PTm n) :=
  entry (siteVectors a H T b (inputs a H b (unitInput a b) d z)) s

theorem high_coefficient (k E V G C b s d z j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hs : Γ ⊢[PRAAx] lt s a.Q) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (label : Γ ⊢[PRAAx] canonical a s) (valid : Γ ⊢[PRAAx] (a.family s).valid)
    (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m) (hj : Γ ⊢[PRAAx] lt j a.degree) :
    let T := records a.records E V G C a.m a.Q b
    let X := active T a.records a.Q (succ d) (visibleNat z)
    let H := sampleDepth a k s
    Γ ⊢[PRAAx] qAgrees a.p k (visibleNat (entry (replayAt a H T b s d z) j))
      (interpolation (siteWeight a.p a.J a.spacing s) j
        (bound a.records (retainedBase a.records a.Q) a.degree a.Q) X a.records s) := by
  intro T X H
  refine coefficient_at_node a.p k a.degree (sampleWidth a s) _ T a.records a.Q (succ d)
    z s (replayAt a H T b s d z) j hp (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) shape ok
    hs hj (le_add_right _ _) (le_add_left _ _) ?_
  exact (site_sample a E V G C b s H d z _ hp hs hb shape ok label valid limited).andE₂

#print axioms high_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
