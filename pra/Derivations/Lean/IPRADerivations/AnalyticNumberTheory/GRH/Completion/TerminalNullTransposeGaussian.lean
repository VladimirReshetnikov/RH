import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockCoefficient

/-! The series is computed by the projected matrix action. A separate
power expansion may witness each of its supported coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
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

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def poweredAction (D I : PTm 1) (Ω : Set (Fm PTm 1)) (N S V r H : PTm 1)
    (R : PTm 2) (Z : PTm 3) (J : PTm 1) : Prop :=
  let d := traceHeightSum V r r
  let U := slotCount a.Q N
  ∀ j : PTm 1, lt j (slotTerms N S V r) ∈ Ω →
    (coefficient (slotFilling N S V r) r d j ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) j U) U ≐ d) ∈ Ω →
    a.poweredCoefficient D I Ω H
      (RationalFiniteFubini.row (TerminalJetChain.second R Z) j J (var 0))

theorem gaussian_of_actions (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I N S V r P H c : PTm 1) (hD : le one D ∈ theory M x)
    (R : PTm 2) (K Z : PTm 3) (J : PTm 1) (f : ZB) (y : PTm 1)
    (rows : a.rowsRealized (theory M x) P R K J)
    (cols : a.columnsRealized (theory M x) N S V r K Z J c f y)
    (terms : a.poweredAction D I (theory M x) N S V r H R Z J) :
    a.gaussianComparison D I (theory M x) N S V r H c (rowDenominator P a.words)
      (a.liftedSchur P f y) := by
  refine ⟨applyRows R Z J,?_,?_⟩
  · intro j hj live degree
    rw [apply_rows_at,slot_inst]
    exact a.powered_replay D I H _ hp hD (terms j hj live degree)
  · have data := prepend (a.realized_rows g P R K J rows)
      (prepend (a.realized_columns g N S V r K Z J c f y cols)
        (by simp [Uses] : Uses (theory M x) []))
    apply close (maximal M x) data
    have eq := a.schur_matrix_value N S V r P R K Z J c f y (item data 0) (item data 1)
    refine a.rational_schur_match P f y H c _ (value_eq (Prf.eqTrans ?_ eq))
    exact (congrFst (gaussian_slot_pair _ _ _ _ _ _)).eqTrans (fst_pair _ _)

#print axioms gaussian_of_actions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
