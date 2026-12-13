import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetWeights

/-! Clear one rational weight using a multiple of its denominator.
The residue is obtained from its signed numerator and the exact quotient. -/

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

def cleared (q D t : PTm n) :=
  quo D (denominatorOf t) * residue q t
ipra_subst cleared [subst_denominatorOf,subst_residue]

theorem remove_denominator (t : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (denominatorOf t)) t ≐ integerCode (numeratorOf t) := by
  have v := scaled_represents (Γ := Γ) (denominatorOf t) t _ _ _
    (represents_self t) (value_eq (.eqRefl _))
  exact (represented_normalize _ _ _ (denominator_positive _) (multiply_guard _ _) v).eqTrans
    (normalize_integer _ _ _ (denominator_positive _) (.eqRefl _))

theorem cleared_agreement (p k D t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] D ≐ denominatorOf t * quo D (denominatorOf t)) :
    Γ ⊢[PRAAx] agreesAt p k (multiply (natCode D) t) (natCode (cleared (pw p k) D t)) := by
  let u := quo D (denominatorOf t)
  have e : Γ ⊢[PRAAx] multiply (natCode D) t ≐ multiply (natCode u) (integerCode (numeratorOf t)) :=
    (multiply_congr ((natCode_congr (h.eqTrans (mul_comm _ _))).eqTrans
      (natCode_multiply _ _).eqSymm) (.eqRefl _)).eqTrans
        ((multiply_associative _ _ _).eqTrans (multiply_congr (.eqRefl _) (remove_denominator _)))
  exact agree_congr e.eqSymm (natCode_multiply _ _)
    (agree_integral_factor hp (nat_integral p u hp) (reverse_agreement hp (basis_agreement p k (fstT t) hp)))

#print axioms remove_denominator
#print axioms cleared_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
