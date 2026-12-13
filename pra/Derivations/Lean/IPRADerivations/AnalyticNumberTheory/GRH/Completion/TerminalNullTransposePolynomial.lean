import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairMatch

/-! Read the two polynomial actions on a common functional. The
result is the scalar jet of the actual slot filling, with its factorials. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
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
open RationalFiniteFubini (subst_row subst_column)
open TerminalJetChain (column_pair pairing pushes pullback_at adjoint_scale covariant)
open TerminalJetChain (pulls value_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalJetDivisibility (coordinates factorialTerms coefficient)
open TerminalFillingKronecker (totalDegree)
open GaussianRationalHorner (qzero)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

def slotPolynomial (Q N S V r : PTm 1) :=
  let d := traceHeightSum V r r
  let U := slotCount Q N
  TerminalJetChain.polynomial (TerminalJetDivisibility.exponents d U) U
    (coordinates false (slotFilling N S V r) r d)

variable (a : FamilyNetwork 1)

def schurPolynomial (K : PTm 3) (f : ZB) (y : PTm 1) :=
  columnAction (atPoint (integerLiftBody f) y) (guardWord a.Q a.base a.records K) a.words

def comparesColumns (N S V r : PTm 1) (K Z : PTm 3) (J c : PTm 1) (f : ZB) (y : PTm 1) :=
  covariant (slotPolynomial a.Q N S V r) Z (a.schurPolynomial K f y) (slotTerms N S V r)
    J (var 0) (normalize (ZT.ofNat c) one)

theorem schur_matrix_value (N S V r P : PTm 1) (R : PTm 2) (K Z : PTm 3) (J c : PTm 1)
    (f : ZB) (y : PTm 1)
    (h : Γ ⊢[PRAAx] readsRow R K a.Q a.base a.records P J (var 0))
    (e : Γ ⊢[PRAAx] a.comparesColumns N S V r K Z J c f y) :
    Γ ⊢[PRAAx] slotJet a.Q N S V r (applyRows R Z J) ≐
      multiply (normalize (ZT.ofNat c) one) (a.rationalSchur P f y) := by
  have rows := guarded_action (Γ := Γ) a.Q a.base a.records K R P J (var 0 : PTm 1)
    (by simpa only [slot_inst] using h)
  simp only [slot_inst] at rows
  have h' := commute_rows (Γ := Γ) (slotPolynomial a.Q N S V r) (integerLiftBody f) R Z
    (guardWord a.Q a.base a.records K) a.words J y (padded a.Q a.base a.records P)
    (slotTerms N S V r) (var 0 : PTm 1) (normalize (ZT.ofNat c) one)
    (by simp only [slot_inst]; exact rows) (by simp only [slot_inst]; exact e)
  simp only [slot_inst] at h'
  exact h'

#print axioms schur_matrix_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
