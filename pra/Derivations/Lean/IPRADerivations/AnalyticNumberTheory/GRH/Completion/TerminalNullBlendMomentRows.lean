import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentRadix

/-! It suffices to compare orders at supported exponents in the radix range and on the required degree slice. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (table subst_table fixed subst_fixed context weights family width sites targets addressed)
open MinorAxis (setup)
open MonomialValue (matrixCell subst_matrixCell)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs scales)
open MinorSubst (volume directionKernel subst_directionKernel pullbackEntry subst_pullbackEntry
  pullbackTerms pullback_terms_at sourcePullback direction_row_jet)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (exponents_at factorial_terms_at)
open GaussianRationalSyntheticBounds (natCode)
open MinorSource (records records_addressed)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalPrimeValuation (nonzero)
open Primes (prime)
open GaussianRationalHorner (qzero)
open ImageReadout (record_layout)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def orderTests (T G C m b D I W A B r H J P u : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  let S := sites T a.records a.Q
  let V := targets T a.records a.Q
  let n := width a.records a.Q
  let d := traceHeightSum V n n
  ∀ i : PTm 1, lt i (slotTerms b S V n) ∈ Ω →
    (TerminalJetDivisibility.coefficient (slotFilling b S V n) n d i ≐ qzero) ∉ Ω →
    lt i (pw (succ d) (slotCount a.Q b)) ∈ Ω →
    (MinorSubst.digitTotal (succ d) (slotCount a.Q b) i ≐ d) ∈ Ω →
    sampledOrders a T G C m b d i D I W A B r H J P u Ω

theorem sampled_rows (g : Generated M x) (T G C m b D I W A B r H J P u : PTm 1)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (layout : MinorSource.layout T a.records a.Q b ∈ theory M x)
    (test : orderTests a T G C m b D I W A B r H J P u (theory M x)) :
    networkRows a T G C m b D I P J u (MinorSubst.seriesCoefficients a.p D I W A B r H)
      (theory M x) := by
  unfold networkRows
  intro S V n d U i hi live _
  have nz : neg (TerminalJetDivisibility.coefficient (slotFilling b S V n) n d i ≐ qzero) ∈
      theory M x := live
  have ctx := prepend layout (prepend nz (by simp [Uses] : Uses (theory M x) []))
  have h := close (maximal M x) ctx (slot_radix a.Q b S V n i (item ctx 0) (item ctx 1))
  exact sampled_readout a g T G C m b d i D I W A B r H J P u hp perm h.1 h.2
    (test i hi live h.1 h.2)

#print axioms sampled_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
