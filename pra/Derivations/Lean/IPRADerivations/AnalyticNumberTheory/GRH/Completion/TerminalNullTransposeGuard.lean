import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeMask

/-! Act with the original matrix on valid words. On all invalid
words the entire row sum vanishes, independently of the functional. -/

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

variable (Q D X : PTm 1) (K : PTm 3) (R : PTm 2) (i J x : PTm n)

theorem guarded_row_live
    (h : Γ ⊢[PRAAx] firstBadSite (inst1 Q x) (inst1 D x) (inst1 X x) i ≐ inst1 Q x) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (TerminalJetChain.second R (guardWord Q D X K)) i J x ≐
      RationalFiniteFubini.row (TerminalJetChain.second R K) i J x := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [h] using [subst_pairT,subst_firstBadSite,subst_inst1]
  rw [← GaussianRationalFubini.row_body_at,← GaussianRationalFubini.row_body_at]
  refine (GaussianRationalFubini.row_entry _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (GaussianRationalFubini.row_entry _ _ _ _).eqSymm)
  rw [TerminalJetChain.second_at,TerminalJetChain.second_at,guard_word_at]
  exact multiply_congr (sel_one (eqb_of_eq h)) (.eqRefl _)

theorem guarded_row_zero
    (h : Γ ⊢[PRAAx] neg (firstBadSite (inst1 Q x) (inst1 D x) (inst1 X x) i ≐ inst1 Q x)) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (TerminalJetChain.second R (guardWord Q D X K)) i J x ≐
      scalarZero := by
  refine TerminalJetChain.sum_of_zero _ _ _ ?_
  ipra_enter [_hj] with [h] using [subst_pairT,subst_firstBadSite,subst_inst1]
  rw [← GaussianRationalFubini.row_body_at]
  refine (GaussianRationalFubini.row_entry _ _ _ _).eqTrans ?_
  rw [TerminalJetChain.second_at,guard_word_at]
  exact (multiply_congr (sel_zero (eqb_of_ne h)) (.eqRefl _)).eqTrans (multiply_zero_left _)

#print axioms guarded_row_live
#print axioms guarded_row_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
