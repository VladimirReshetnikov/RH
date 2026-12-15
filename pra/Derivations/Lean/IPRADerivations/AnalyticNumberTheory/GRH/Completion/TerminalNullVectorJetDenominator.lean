import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetWeights

/-! Tabulate the functional before clearing it so every source exponent
uses the same positive denominator, including at an empty horizon. -/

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
open RationalSupMetric (rowDenominator rowDenominator_positive inner_quotient_clears
  subst_rowDenominator subst_denominatorOf)
open RationalNormalForm (denominator_positive normalize_well_formed)
open RationalSignedCommonDenominator (represented_normalize)
open RationalRepresentations (represents_self)
open RationalArithmetic (multiply_guard)
open TerminalJetChain (value_eq)
open RationalIntegerNormalization (normalize_integer)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def common (F : PTm 2) (J x : PTm n) :=
  rowDenominator (sequence F J x) J
ipra_subst common [subst_sequence,subst_rowDenominator]

theorem common_positive (F : PTm 2) (J x : PTm n) :
    Γ ⊢[PRAAx] le one (common F J x) :=
  Common.one_le_of_pos (rowDenominator_positive _ _)

theorem common_clears (F : PTm 2) (J x j : PTm n) (hj : Γ ⊢[PRAAx] lt j J) :
    let D := common F J x
    let d := denominatorOf (inst2 F j x)
    Γ ⊢[PRAAx] D ≐ d * quo D d := by
  intro D d
  have eq : Γ ⊢[PRAAx] denominatorOf (entry (sequence F J x) j) ≐ d :=
    congrSucc (congrSnd (sequence_decode F hj))
  exact (inner_quotient_clears _ _ _ hj).eqTrans
    (congrMul eq (congrAp2 quoF (.eqRefl _) eq))

def factors (F : PTm 2) (p k J : PTm 1) : PTm 2 :=
  let x := var 1
  cleared (pw (inst1 p x) (inst1 k x)) (common F (inst1 J x) x) F

theorem factors_at (F : PTm 2) (p k J : PTm 1) (i x : PTm n) :
    inst2 (factors F p k J) i x =
      cleared (pw (inst1 p x) (inst1 k x)) (common F (inst1 J x) x) (inst2 F i x) := by
  simp only [factors,inst2,subst_cleared,subst_inst1,subst_common,pw,subst_ap2,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

#print axioms common_positive
#print axioms common_clears
#print axioms factors_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
