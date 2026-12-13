import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeDerivative

/-! Read the changed polynomial identity one source coefficient at a time in a generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open TerminalJetChain (pushes pulls covariant adjoint adjoint_scale value_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def changedColumns (Ω : Set (Fm PTm 1)) (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    (RationalFiniteFubini.column (TerminalJetChain.first (slotPolynomial a.Q N S V r) Z)
      j (slotTerms N S V r) (var 0) ≐
      multiply (normalize (ZT.ofNat c) one)
        (inst2 (changeWeights a a.pivotMatrix K a.fullWords f y) j (var 0))) ∈ Ω

theorem realized_changes (g : Generated M x) (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1)
    (h : a.changedColumns (theory M x) N S V r K Z J c f y) :
    a.afterChange N S V r a.pivotMatrix K Z a.fullWords J c f y ∈ theory M x := by
  rw [afterChange,covariant,all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,subst_multiply,
    RationalFiniteFubini.subst_column,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact h

#print axioms realized_changes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
