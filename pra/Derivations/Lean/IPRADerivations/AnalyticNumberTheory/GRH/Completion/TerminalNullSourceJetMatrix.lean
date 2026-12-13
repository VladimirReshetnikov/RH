import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceJetFactorial

/-! The matrix of filling coefficients sends the source functional
to the derivative jets for the corresponding words. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A : PTm 2) (r d U : PTm 1) (G : PTm 2)

def fillingMatrix : PTm 3 :=
  fstT (coefficient (inst2 A (var 0) (var 2)) (inst1 r (var 2)) (inst1 d (var 2)) (var 1))

theorem filling_matrix_at (i j x : PTm n) :
    inst3 (fillingMatrix A r d) i j x =
      fstT (coefficient (inst2 A i x) (inst1 r x) (inst1 d x) j) := by
  simp only [fillingMatrix,inst3,subst_fstT,subst_coefficient,subst_inst2,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

def jetFunctional := TerminalJetChain.source (TerminalJetDivisibility.exponents d U) U G

def rowJet (i : PTm 1) (J x : PTm n) :=
  rationalJet (factorialTerms (TerminalJetDivisibility.exponents d U) U) G
    (coordinates false (inst2 A i (var 0)) r d) J x

theorem row_jet_value (i : PTm 1) (J x : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row
      (TerminalJetChain.second (jetFunctional d U G) (fillingMatrix A r d)) (inst1 i x) J x ≐
      rowJet A r d U G i J x := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.row_body_at]
  refine (GaussianRationalFubini.row_entry _ _ _ _).eqTrans ?_
  unfold jetFunctional
  rw [TerminalJetChain.second_at,filling_matrix_at,TerminalJetChain.source_at,
    rational_body_at,TerminalJetDivisibility.factorial_terms_at,coordinates_at]
  simp only [inst1,subst_inst2,Syn.subst_var,Matrix.cons_val_zero]
  exact coefficient_action _ _ _ _ _ _

#print axioms filling_matrix_at
#print axioms row_jet_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
