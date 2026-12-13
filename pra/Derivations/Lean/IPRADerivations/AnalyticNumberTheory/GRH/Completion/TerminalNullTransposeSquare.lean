import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeColumns

/-! Commute two rational matrix actions with a scalar. Match the
polynomial coefficients column by column before applying the same functional.
The left matrix may already include projection to one extension coordinate. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def applyRows (R : PTm 2) (Z : PTm 3) (J : PTm 1) : PTm 2 :=
  RationalFiniteFubini.row (TerminalJetChain.second R Z) (var 0) (inst1 J (var 1)) (var 1)

theorem apply_rows_at (R : PTm 2) (Z : PTm 3) (J : PTm 1) (i x : PTm n) :
    inst2 (applyRows R Z J) i x =
      RationalFiniteFubini.row (TerminalJetChain.second R Z) i (inst1 J x) x := by
  simp only [applyRows,inst2,RationalFiniteFubini.subst_row,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem apply_rows_pulls (R : PTm 2) (Z : PTm 3) (J : PTm 1) (T x : PTm n) :
    Γ ⊢[PRAAx] pulls R Z (applyRows R Z J) T (inst1 J x) x := by
  unfold pulls
  ipra_enter [_hi] using [subst_inst1]
  rw [apply_rows_at]
  exact .eqRefl _

theorem commute_rows (A L R : PTm 2) (Z K : PTm 3) (W J y : PTm 1) (P T x c : PTm n)
    (rows : Γ ⊢[PRAAx] rowAction R K (inst1 W x) P (inst1 J x) x)
    (cols : Γ ⊢[PRAAx] covariant A Z (columnAction (atPoint L y) K W) T (inst1 J x) x c) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing A (applyRows R Z J) T x ≐
      multiply c (pairRow L (inst1 W x) P (inst1 y x)) :=
  (adjoint_scale _ _ _ _ _ _ _ _ _ (apply_rows_pulls _ _ _ _ _) cols).eqTrans
    (multiply_congr (.eqRefl _) (transpose_pair _ _ _ _ _ _ _ _ rows).eqSymm)

#print axioms apply_rows_at
#print axioms apply_rows_pulls
#print axioms commute_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
