import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftBandProof

/-! Compute the cleared derivative row as a weighted sum of vectors.
Only the final coordinate read depends on the selected detector. -/

set_option autoImplicit false
set_option maxHeartbeats 1290000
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
open RationalSumLinearity (sum_homogeneous scaled_term)
open MinorLift (substitute_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowVector (p k F : PTm 1) (A : PTm 2) (B : PTm 3) (J i : PTm 1) :=
  weightedVector (factors A p k J) (fixedRow B i) (pw p k) F J (var 0 : PTm 1)

theorem clear_entry (p k D t z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] D ≐ denominatorOf t * quo D (denominatorOf t)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode D) (multiply (natCode z) t))
      (natCode (cleared (pw p k) D t * z)) := by
  refine agree_congr ?_ (.eqRefl _) (multiply_natural z hp (cleared_agreement p k D t hp h))
  exact (multiply_associative _ _ _).eqTrans (multiply_congr (.eqRefl _) (multiply_commutative _ _))

theorem row_agrees {Γ : List (Fm PTm 1)} (p k F : PTm 1) (A : PTm 2) (B : PTm 3) (J i l : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] agreesAt p k
      (multiply (natCode (common A J (var 0))) (RationalFiniteFubini.row (second A (project B l)) i J (var 0)))
      (natCode (entry (rowVector p k F A B J i) l)) := by
  unfold rowVector RationalFiniteFubini.row
  refine agree_congr (sum_homogeneous _ _ _ _) (.eqRefl _) ?_
  refine vector_contraction _ _ _ _ _ _ _ _ _ _ hp hl ?_
  ipra_enter [hj] with [hp] using [subst_pairT,subst_prime,subst_natCode,subst_common]
  rw [factors_at,fixed_row_at]
  refine agree_congr (scaled_term _ _ _ _).eqSymm (.eqRefl _) ?_
  refine agree_congr (multiply_congr (.eqRefl _) (row_entry _ _ _ _).eqSymm) (.eqRefl _) ?_
  rw [second_at,project_at]
  simp only [substitute_slot]
  exact clear_entry _ _ _ _ _ hp (common_clears _ _ _ _ hj)

#print axioms clear_entry
#print axioms row_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
