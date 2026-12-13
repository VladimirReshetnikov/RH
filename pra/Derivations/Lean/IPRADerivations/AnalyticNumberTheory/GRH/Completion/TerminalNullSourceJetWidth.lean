import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetTable

/-! A primitive recursive common width from the sum of the individual
filling lengths. Every valid index is covered without a maximum witness. -/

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

variable (A : PTm 2) (r d : PTm 1)

def widthBody : PTm 2 :=
  succ (fillingHorizon A (succ (inst1 d (var 1))) (inst1 r (var 1)))

def commonWidth (W : PTm 1) := ap2 (sumF (widthBody A r d)) W (var 0 : PTm 1)

theorem width_body_at (i x : PTm n) :
    Syn.subst ![i,x] (widthBody A r d) =
      succ (fillingHorizon (inst2 A i x) (succ (inst1 d x)) (inst1 r x)) := by
  simp only [widthBody,inst2,PTm.subst_succ,subst_fillingHorizon,subst_inst1,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem width_covered {Δ : List (Fm PTm 1)} (W i : PTm 1) (hi : Δ ⊢[PRAAx] lt i W) :
    Δ ⊢[PRAAx] le (succ (fillingHorizon (inst2 A i (var 0)) (succ d) r))
      (commonWidth A r d W) := by
  let b := widthBody A r d
  have eq := (congrAp2 (sumF b) (eq_add_of_le hi) (.eqRefl (var 0 : PTm 1))).eqTrans
    (sum_split _ _ _ _)
  refine le_trans ?_ (le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _))
  have h := sum_succ (Γ := Δ) (widthBody A r d) i (var 0 : PTm 1)
  rw [width_body_at,slot_inst,slot_inst] at h
  exact le_congr (.eqRefl _) h.eqSymm (le_add_left _ _)

#print axioms width_body_at
#print axioms width_covered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
