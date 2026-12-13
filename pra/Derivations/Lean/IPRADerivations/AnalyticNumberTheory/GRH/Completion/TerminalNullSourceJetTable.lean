import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetMatrix

/-! Compute a single row of jets from the family of filling polynomials.
The table can include all words before the digit validity test. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionTable (R : PTm 2) (K : PTm 3) (W J : PTm 1) :=
  sequence (applyRows R K J) W (var 0 : PTm 1)

variable {Δ : List (Fm PTm 1)}

theorem action_table_at (R : PTm 2) (K : PTm 3) (W J i : PTm 1)
    (hi : Δ ⊢[PRAAx] lt i W) :
    Δ ⊢[PRAAx] entry (actionTable R K W J) i ≐
      RationalFiniteFubini.row (TerminalJetChain.second R K) i J (var 0) := by
  refine (sequence_decode (applyRows R K J) hi).eqTrans ?_
  rw [apply_rows_at,slot_inst]
  exact .eqRefl _

variable (a : FamilyNetwork 1) (A : PTm 2) (r d U : PTm 1) (G : PTm 2) (J : PTm 1)

def derivativeRow := actionTable (jetFunctional d U G) (fillingMatrix A r d) a.words J

theorem derivative_row_at (i : PTm 1) (hi : Δ ⊢[PRAAx] lt i a.words) :
    Δ ⊢[PRAAx] entry (derivativeRow a A r d U G J) i ≐ rowJet A r d U G i J (var 0) := by
  have h := row_jet_value (Γ := Δ) A r d U G i J (var 0 : PTm 1)
  rw [slot_inst] at h
  exact (action_table_at _ _ _ _ _ hi).eqTrans h

#print axioms action_table_at
#print axioms derivative_row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
