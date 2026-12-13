import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeGuard

/-! Obtain the matrix action on the padded row from identities on
valid words alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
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
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readsRow (R : PTm 2) (K : PTm 3) (Q D X P J x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (pw D Q)) ⟶
    tupleFits (Syn.shift Q) (Syn.shift D) (Syn.shift X) (var 0) ⟶
    entry (Syn.shift P) (var 0) ≐
      RationalFiniteFubini.row (TerminalJetChain.second R K) (var 0) (Syn.shift J) (Syn.shift x))

theorem guarded_action (Q D X : PTm 1) (K : PTm 3) (R : PTm 2) (P J x : PTm n)
    (h : Γ ⊢[PRAAx] readsRow R K (inst1 Q x) (inst1 D x) (inst1 X x) P J x) :
    Γ ⊢[PRAAx] rowAction R (guardWord Q D X K) (pw (inst1 D x) (inst1 Q x))
      (padded (inst1 Q x) (inst1 D x) (inst1 X x) P) J x := by
  unfold rowAction
  ipra_enter [hi] using [subst_padded,subst_inst1]
  have step := h.allOpen
  simp only [Syn.shift,pw,subst_ap2,subst_inst1] at step
  have read := step.wk.impE hi
  refine (padded_code_at _ _ _ _ _ hi).eqTrans ?_
  unfold paddedCode
  ipra_cases (eq_or_ne (firstBadSite (inst1 Q (Syn.shift x)) (inst1 D (Syn.shift x))
    (inst1 X (Syn.shift x)) (var 0)) (inst1 Q (Syn.shift x))) as [ok,bad] with [read]
  · exact (sel_one (eqb_of_eq ok)).eqTrans ((read.impE (fits_of_end _ _ _ _ ok)).eqTrans
      (guarded_row_live Q D X K R _ _ _ ok).eqSymm)
  · exact (sel_zero (eqb_of_ne bad)).eqTrans (padding_scalar.eqTrans
      (guarded_row_zero Q D X K R _ _ _ bad).eqSymm)

#print axioms guarded_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
