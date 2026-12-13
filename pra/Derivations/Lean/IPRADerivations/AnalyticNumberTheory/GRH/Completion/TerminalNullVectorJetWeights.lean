import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetSamples

/-! Use the same residue rule for the two filling programs and keep each column as a whole vector. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)
open GaussianRationalFubini (columnBody column_entry rowBody row_entry)
open RationalFiniteFubini (column row)
open TerminalJetChain (first first_at second second_at)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fixedColumn (B : PTm 3) (j : PTm 1) : PTm 2 :=
  inst3 B (var 0) (inst1 j (var 1)) (var 1)

def fixedRow (B : PTm 3) (i : PTm 1) : PTm 2 :=
  inst3 B (inst1 i (var 1)) (var 0) (var 1)

def weights (p k : PTm 1) (A : PTm 2) : PTm 2 :=
  residue (pw (inst1 p (var 1)) (inst1 k (var 1))) A

theorem fixed_column_at (B : PTm 3) (j : PTm 1) (i x : PTm n) :
    inst2 (fixedColumn B j) i x = inst3 B i (inst1 j x) x := by
  simp only [fixedColumn,inst2,subst_inst3,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem fixed_row_at (B : PTm 3) (i : PTm 1) (j x : PTm n) :
    inst2 (fixedRow B i) j x = inst3 B (inst1 i x) j x := by
  simp only [fixedRow,inst2,subst_inst3,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem weights_at (p k : PTm 1) (A : PTm 2) (i x : PTm n) :
    inst2 (weights p k A) i x = residue (pw (inst1 p x) (inst1 k x)) (inst2 A i x) := by
  simp only [weights,inst2,subst_residue,subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,
    pw,subst_ap2]

def combine (p k F N : PTm 1) (A V : PTm 2) :=
  weightedVector (weights p k A) V (pw p k) F N (var 0 : PTm 1)

#print axioms fixed_column_at
#print axioms fixed_row_at
#print axioms weights_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
