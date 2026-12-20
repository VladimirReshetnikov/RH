import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeDerivative

/-! Check the changed polynomial identity coefficient by coefficient at a model point. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def changedColumns (Ω : Set (Fm PTm 1)) (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    (RationalFiniteFubini.column (TerminalJetChain.first (slotPolynomial a.Q N S V r) Z)
      j (slotTerms N S V r) (var 0) ≐
      multiply (normalize (ZT.ofNat c) one)
        (inst2 (changeWeights a a.pivotMatrix K a.fullWords f y) j (var 0))) ∈ Ω

theorem realized_changes (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1)
    (h : a.changedColumns (theory M x) N S V r K Z J c f y) :
    a.afterChange N S V r a.pivotMatrix K Z a.fullWords J c f y ∈ theory M x :=
  RationalKernel.covariant_in_model h

#print axioms realized_changes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
