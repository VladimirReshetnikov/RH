import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetTable

/-! A rectangular matrix can use a common width for all words.
Terms beyond the individual polynomial horizon vanish exactly. -/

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
open TerminalJetDivisibility (coordinates_at subst_coefficient)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalSignedCommonDenominator (represented_normalize)
open TerminalJetExponential (rationalJet rational_body_at)
open RationalArithmetic (multiply_guard)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length)
open TerminalFillingPolynomialProduct (fillingHorizon)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalFillingPolynomialProduct (subst_fillingHorizon)
open GaussianRationalLowCoefficientConvolution (exponent_outside)
open TerminalJetExponential (rationalBody add_zero_right multiply_zero_left)
open RationalFiniteSum (subst_sum sum_succ sum_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (F r d : PTm 1) (c G : PTm 2)

def jetWidth (x : PTm n) :=
  succ (fillingHorizon (inst1 F x) (succ (inst1 d x)) (inst1 r x))
ipra_subst jetWidth

theorem jet_tail_zero (j x : PTm n) (h : Γ ⊢[PRAAx] le (jetWidth F r d x) j) :
    Γ ⊢[PRAAx] inst2 (rationalBody c G (coordinates false F r d)) j x ≐ scalarZero := by
  have z : Γ ⊢[PRAAx] coefficient (inst1 F x) (inst1 r x) (inst1 d x) j ≐ qzero :=
    exponent_outside _ _ _ h
  rw [rational_body_at,coordinates_at]
  refine (multiply_congr ?_ (.eqRefl _)).eqTrans (multiply_zero_left _)
  refine (coefficient_factorial _ _ _ _ _).eqSymm.eqTrans ?_
  have real := (congrFst z).eqTrans RationalGaussianRealPart.real_zero
  exact (multiply_congr (.eqRefl _) real).eqTrans (TerminalJetExponential.multiply_zero_right _)

theorem jet_tail (t x : PTm n) :
    Γ ⊢[PRAAx] rationalJet c G (coordinates false F r d) (jetWidth F r d x+t) x ≐
      rationalJet c G (coordinates false F r d) (jetWidth F r d x) x := by
  unfold rationalJet
  ipra_induct_upto t using [subst_jetWidth,subst_sum]
  · exact RationalSumSegments.sum_congr _ (add_zero _) (.eqRefl _)
  · ipra_step [ih,_hi] using [subst_jetWidth,subst_sum]
    refine (RationalSumSegments.sum_congr _ (add_succ _ _) (.eqRefl _)).eqTrans ?_
    exact (RationalFiniteSum.sum_succ _ _ _).eqTrans ((RationalAlgebra.add_congr (.eqRefl _)
      (jet_tail_zero F r d c G _ (Syn.shift x) (le_add_right _ (var 0)))).eqTrans
      ((add_zero_right _ (sum_well_formed _ _ _)).eqTrans ih))

#print axioms jet_tail_zero
#print axioms jet_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
