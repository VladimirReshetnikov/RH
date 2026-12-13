import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetColumns

/-! The retained filling coefficient column is projected after the sum of vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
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

def sourceColumn (a : FamilyNetwork 1) (P b : PTm 1) (A : PTm 2) (s d j : PTm 1) :=
  combine a.p (succ P) a.degree a.fullWords (fixedColumn (fillingMatrix A s d) j)
    (samples a (succ P) b)

theorem retained_projection (a : FamilyNetwork 1) (P b l : PTm 1)
    (A : PTm 2) (s d j : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] agreesAt a.p (succ P)
      (column (first (readVector (samples a (succ P) b) l) (fillingMatrix A s d))
        j a.fullWords (var 0)) (natCode (entry (sourceColumn a P b A s d j) l)) := by
  unfold sourceColumn combine column
  refine vector_contraction _ _ _ _ _ _ _ _ _ _ hp hl ?_
  ipra_enter [_hi] with [hp] using [subst_pairT,subst_prime]
  rw [weights_at,fixed_column_at,← GaussianRationalFubini.column_body_at]
  refine agree_congr (column_entry _ _ _ _).eqSymm (.eqRefl _) ?_
  rw [first_at,read_vector_at]
  simp only [filling_matrix_at,MinorLift.substitute_slot]
  exact agree_congr (multiply_commutative _ _) (.eqRefl _)
    (multiply_natural _ hp (filling_residue _ _ _ _ _ _ hp))

#print axioms retained_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
