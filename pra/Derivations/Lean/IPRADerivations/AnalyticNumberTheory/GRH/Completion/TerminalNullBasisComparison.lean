import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBasisAdjoint

/-! A polynomial identity after the basis change supplies the
signed jet congruence at every precision, with the original denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 2490000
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
open TerminalNullFrame.FamilyNetwork (slotPolynomial)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def afterChange (N S V r : PTm 1) (B K Z : PTm 3) (L J c : PTm 1) (f : ZB) (y : PTm 1) :=
  covariant (slotPolynomial a.Q N S V r) Z (changeWeights a B K L f y)
    (slotTerms N S V r) J (var 0) (normalize (ZT.ofNat c) one)

theorem change_jet_value (N S V r : PTm 1) (B K Z : PTm 3) (L J c : PTm 1)
    (f : ZB) (y : PTm 1) (F : PTm 2)
    (h : Γ ⊢[PRAAx] a.afterChange N S V r B K Z L J c f y) :
    Γ ⊢[PRAAx] slotJet a.Q N S V r (applyRows F Z J) ≐
      multiply (normalize (ZT.ofNat c) one) (a.rationalSchur (changeJets B K F a.words L J) f y) := by
  have pulls := apply_rows_pulls (Γ := Γ) F Z J (slotTerms N S V r) (var 0 : PTm 1)
  rw [slot_inst] at pulls
  exact (TerminalJetChain.adjoint_scale _ _ _ _ _ _ _ _ _ pulls h).eqTrans
    (multiply_congr (.eqRefl _) (transpose_twice a F B K L J f y).eqSymm)

theorem change_jet_match (N S V r : PTm 1) (B K Z : PTm 3) (L J H c : PTm 1)
    (f : ZB) (y : PTm 1) (F : PTm 2)
    (h : Γ ⊢[PRAAx] a.afterChange N S V r B K Z L J c f y) :
    let P := changeJets B K F a.words L J
    Γ ⊢[PRAAx] matchesSignedJet a.p H c (rowDenominator P a.words)
      (fstT (gaussianSlotJet a.Q N S V r (applyRows F Z J))) (a.liftedSchur P f y) := by
  intro P
  have e := a.change_jet_value N S V r B K Z L J c f y F h
  refine a.rational_schur_match P f y H c _ (value_eq (Prf.eqTrans ?_ e))
  exact (congrFst (gaussian_slot_pair _ _ _ _ _ _)).eqTrans (fst_pair _ _)

#print axioms change_jet_value
#print axioms change_jet_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
