import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetEstimate

/-! Change basis after taking the jets. The transpose acts on the
integer representatives before they are paired with the unaltered jets. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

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

theorem sequence_reads {n : ℕ} {Δ : List (Fm PTm n)} (R : PTm 2) (B : PTm 3)
    (L : PTm 1) (Q D X x : PTm n) :
    Δ ⊢[PRAAx] readsRow R B Q D X
      (Foundations.MasterCertificate.sequence (applyRows R B L) (pw D Q) x) (inst1 L x) x := by
  unfold readsRow
  ipra_enter [hi,_fits] using [Foundations.MasterCertificate.subst_sequence,subst_inst1]
  refine (Foundations.MasterCertificate.sequence_decode (applyRows R B L) hi).eqTrans ?_
  rw [apply_rows_at]
  exact .eqRefl _

variable (a : FamilyNetwork 1)

theorem transpose_basis (R : PTm 2) (B : PTm 3) (L : PTm 1) (f : ZB) (y : PTm 1) :
    Γ ⊢[PRAAx] a.rationalSchur (actionTable R B a.words L) f y ≐
      TerminalJetChain.pairing (a.schurPolynomial B f y) R L (var 0) := by
  let P := actionTable R B a.words L
  have reads := sequence_reads (Δ := Γ) R B L a.Q a.base a.records (var 0 : PTm 1)
  rw [slot_inst] at reads
  have rows := guarded_action (Γ := Γ) a.Q a.base a.records B R P L (var 0 : PTm 1)
    (by simp only [slot_inst]; exact reads)
  simp only [slot_inst] at rows
  have h := transpose_pair (Γ := Γ) (integerLiftBody f) R (guardWord a.Q a.base a.records B)
    a.words y (padded a.Q a.base a.records P) L (var 0 : PTm 1)
    (by simp only [slot_inst]; exact rows)
  simp only [slot_inst] at h
  exact h

#print axioms sequence_reads
#print axioms transpose_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
