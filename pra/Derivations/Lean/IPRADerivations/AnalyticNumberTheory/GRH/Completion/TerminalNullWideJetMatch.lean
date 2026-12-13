import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetSource

/-! Compare the signed jet with a fixed row using its rational pairing at the working width. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (factorialTerms)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalJetChain (pairing multiply_at)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

theorem paired_jet_match (N S V r : PTm 1) (K Z : PTm 3) (J H c : PTm 1)
    (f : ZB) (y : PTm 1) (F : PTm 2) (hp : Γ ⊢[PRAAx] prime a.p)
    (R : PTm 1)
    (tr : Γ ⊢[PRAAx] a.rationalSchur R f y ≐
      TerminalJetChain.pairing (changeWeights a a.pivotMatrix K a.fullWords f y) F J (var 0))
    (h : Γ ⊢[PRAAx] closeColumns (slotPolynomial a.Q N S V r) F Z
      (changeWeights a a.pivotMatrix K a.fullWords f y) (slotTerms N S V r) J
        (var 0) (normalize (ZT.ofNat c) one) a.p (succ H)) :
    Γ ⊢[PRAAx] matchesSignedJet a.p H c (rowDenominator R a.words)
      (fstT (gaussianSlotJet a.Q N S V r (applyRows F Z J))) (a.liftedSchur R f y) := by
  have pull := apply_rows_pulls (Γ := Γ) F Z J (slotTerms N S V r) (var 0 : PTm 1)
  rw [slot_inst] at pull
  have cmp := compare_adjoint _ _ _ _ _ _ _ _ _ _ _ hp pull h
  have pair := gaussian_slot_pair (Δ := Γ) a.Q N S V r (applyRows F Z J)
  refine signed_match_of_agreement _ _ _ _ _ _ _ hp ?_ (agree_congr
    (multiply_congr (.eqRefl _) tr.eqSymm)
    ((congrFst pair).eqTrans (fst_pair _ _)).eqSymm cmp)
  exact scaled_represents _ _ _ _ _ (a.rational_schur_represents R f y) (TerminalJetChain.value_eq (.eqRefl _))

#print axioms paired_jet_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
