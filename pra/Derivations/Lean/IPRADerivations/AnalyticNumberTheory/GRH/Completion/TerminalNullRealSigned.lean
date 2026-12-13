import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedEstimate

/-! Transport the signed cross product through the real component
of the full Gaussian jet. The exponential lists can be supplied only
on the support of the determinant polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalHorner (qzero)
open TerminalJetDivisibility (coefficient)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (filling_degree)
open TerminalFillingSupportTrace (coefficientSupported)
open RationalSupMetric (subst_numeratorOf subst_denominatorOf)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def gaussianComparison (D I : PTm 1) (Ω : Set (Fm PTm 1)) (N S V r H c W : PTm 1) (t : ZT 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q N
  ∃ G : PTm 2,
    (∀ j : PTm 1, lt j (slotTerms N S V r) ∈ Ω →
      (coefficient (slotFilling N S V r) r d j ≐ qzero) ∉ Ω →
      (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ Ω →
      a.replayedCoefficient D I Ω H (inst2 G j (var 0))) ∧
    matchesSignedJet a.p H c W (fstT (gaussianSlotJet a.Q N S V r G)) t ∈ Ω

theorem slot_match_signed {Δ : List (Fm PTm 1)} (p H c W Q N S V r : PTm 1) (G : PTm 2) (t : ZT 1)
    (h : Δ ⊢[PRAAx] matchesSignedJet p H c W (fstT (gaussianSlotJet Q N S V r G)) t) :
    Δ ⊢[PRAAx] matchesSignedJet p H c W (slotJet Q N S V r (slotSeries N S V r G)) t := by
  unfold matchesSignedJet
  ipra_rw [slot_series_real Q N S V r G] using
    [Foundations.GapDecision.subst_zabs,subst_denominatorOf,subst_numeratorOf]
  exact h

theorem signed_gaussian_terms (D I N S V r H c W : PTm 1) (t : ZT 1)
    (layout : slotLayout a.Q N S V r ∈ theory M x)
    (cmp : a.gaussianComparison D I (theory M x) N S V r H c W t) :
    ∃ G : PTm 2,
      (∀ j : PTm 1, lt j (slotTerms N S V r) ∈ theory M x →
        a.replayedCoefficient D I (theory M x) H (inst2 G j (var 0))) ∧
      matchesSignedJet a.p H c W (slotJet a.Q N S V r G) t ∈ theory M x := by
  obtain ⟨G,terms,eq⟩ := cmp
  refine ⟨slotSeries N S V r G,?_,?_⟩
  · intro j hj
    rw [slot_series_at]
    exact a.replayed_supported D I H _ _ (fun live =>
      terms j hj live (a.supported_slot_degree N S V r j layout live))
  · have use := prepend eq (by simp [Uses] : Uses (theory M x) [])
    exact close (maximal M x) use (slot_match_signed a.p H c W a.Q N S V r G t (item use 0))

#print axioms slot_match_signed
#print axioms signed_gaussian_terms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
