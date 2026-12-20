import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionCoefficient
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! Reduce the substitution comparison to the original retained products with their natural multiplicative scale. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalIntegerNormalization (normalize)
open RationalArithmetic (multiply)
open RationalFiniteFubini (column)
open RationalPrimeDivisibility (reverse_agreement nat_integral sDivisible_mono)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def retainedAccuracy (Ω : Set (Fm PTm 1)) (P b l S V r : PTm 1)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    agreesAt a.p (succ P)
      (multiply (normalize (ZT.ofNat c) one)
        (a.retainedCoefficient P b l A s (traceHeightSum V r r) j))
      (column (TerminalJetChain.first (slotPolynomial a.Q b S V r) Z)
        j (slotTerms b S V r) (var 0)) ∈ Ω

theorem accuracy_of_retained (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (P b l S V r : PTm 1) (hl : lt l a.degree ∈ theory M x)
    (A : PTm 2) (s : PTm 1) (Z : PTm 3) (J c : PTm 1)
    (h : a.retainedAccuracy (theory M x) P b l S V r A s Z J c) :
    a.coefficientAccuracy (theory M x) P b l S V r (fillingMatrix A s (traceHeightSum V r r))
      Z J c := by
  intro j hj
  have e := a.retained_coefficient_agrees hp ok P b l hl A s (traceHeightSum V r r) j
  have ctx := ipra_uses [hp, e, h j hj]
  have pr := item ctx 0
  have back := reverse_agreement pr (item ctx 1)
  exact of_derivation ctx (agree_chain pr
    (agree_integral_factor pr (nat_integral _ c pr) (sDivisible_mono pr (le_succ_self _) back))
    (item ctx 2))

#print axioms accuracy_of_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
