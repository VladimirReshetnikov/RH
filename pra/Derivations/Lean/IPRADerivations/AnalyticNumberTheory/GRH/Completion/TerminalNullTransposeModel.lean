import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposePolynomial

/-! The action equations may be checked separately at each internal
word and monomial of a generated arithmetic model. -/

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

def rowsRealized (Ω : Set (Fm PTm 1)) (P : PTm 1) (R : PTm 2) (K : PTm 3) (J : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i a.words ∈ Ω → tupleFits a.Q a.base a.records i ∈ Ω →
    (entry P i ≐ RationalFiniteFubini.row (TerminalJetChain.second R K) i J (var 0)) ∈ Ω

def columnsRealized (Ω : Set (Fm PTm 1)) (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1) : Prop :=
  ∀ j : PTm 1, lt j J ∈ Ω →
    (RationalFiniteFubini.column (TerminalJetChain.first (slotPolynomial a.Q N S V r) Z)
      j (slotTerms N S V r) (var 0) ≐
      multiply (normalize (ZT.ofNat c) one) (inst2 (a.schurPolynomial K f y) j (var 0))) ∈ Ω

theorem realized_rows (g : Generated M x) (P : PTm 1) (R : PTm 2) (K : PTm 3) (J : PTm 1)
    (h : a.rowsRealized (theory M x) P R K J) :
    readsRow R K a.Q a.base a.records P J (var 0) ∈ theory M x := by
  rw [readsRow,all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_tupleFits,subst_entry,
    RationalFiniteFubini.subst_row,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact h

theorem realized_columns (g : Generated M x) (N S V r : PTm 1) (K Z : PTm 3)
    (J c : PTm 1) (f : ZB) (y : PTm 1)
    (h : a.columnsRealized (theory M x) N S V r K Z J c f y) :
    a.comparesColumns N S V r K Z J c f y ∈ theory M x := by
  rw [comparesColumns,covariant,all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,subst_multiply,
    RationalFiniteFubini.subst_column,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  exact h

#print axioms realized_rows
#print axioms realized_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
