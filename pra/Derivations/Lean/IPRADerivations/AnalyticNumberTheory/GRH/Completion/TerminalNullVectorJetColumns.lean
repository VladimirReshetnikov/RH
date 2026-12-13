import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftBandProof

/-! At each source exponent, a single vector sum works for every
coordinate. Its weights are the signed coefficients of the slot filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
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

variable {Γ : List (Fm PTm 1)}

def slotColumn (p k F b S V r : PTm 1) (B : PTm 3) (j : PTm 1) :=
  combine p k F (slotTerms b S V r) (slotScalar b S V r) (fixedColumn B j)

theorem slot_column_agrees (p k F b S V r : PTm 1) (B : PTm 3) (j l : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] agreesAt p k (column (first (slotScalar b S V r) (project B l)) j
      (slotTerms b S V r) (var 0))
      (natCode (entry (slotColumn p k F b S V r B j) l)) := by
  unfold slotColumn combine column
  refine vector_contraction _ _ _ _ _ _ _ _ _ _ hp hl ?_
  ipra_enter [_hi] with [hp] using [subst_pairT,subst_prime]
  rw [weights_at,fixed_column_at,← GaussianRationalFubini.column_body_at]
  refine agree_congr (column_entry _ _ _ _).eqSymm (.eqRefl _) ?_
  rw [first_at,project_at]
  simp only [slot_scalar_at,MinorLift.substitute_slot]
  exact multiply_natural _ hp (filling_residue _ _ _ _ _ _ hp)

#print axioms slot_column_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
