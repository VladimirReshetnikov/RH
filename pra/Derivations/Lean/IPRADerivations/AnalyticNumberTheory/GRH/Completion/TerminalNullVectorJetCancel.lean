import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetDenominator

/-! A zero residue of the cleared row pays for the row valuation after
subtracting exactly the order of the common denominator. -/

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
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open SpreadCodedPAdicIntegrality (sDivisible_normalize)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open PolynomialBisection (zle_add zle_congr zle_refl)
local notation "ν" => RationalPrimeValuation.value

variable {Γ : List (Fm PTm 1)}

theorem cancel_common (p k D t z : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] agreesAt p (val p D+k) (multiply (natCode D) t) (natCode z))
    (hz : Γ ⊢[PRAAx] z ≐ zero) :
    Γ ⊢[PRAAx] nonzero t ⟶ zle (ZT.ofNat k) (ν p t) := by
  have paid := FamilyNetwork.price_of_residue _ _ _ _ hp (multiply_guard _ _) h
    (sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
      (dvd_congr ((zabs_ofNat _).eqTrans hz).eqSymm (rem_zero _)))
  ipra_enter [ht] with [hp,hd,paid]
  have m := natural_multiple_value p D t hp hd ht
  refine zle_congr ?_ ?_ (zle_add (paid.impE m.andE₁) (zle_refl (-(ZT.ofNat (val p D)))))
  · simp only [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat,Q.mk_add,map_add]
    ring
  · rw [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_eq m.andE₂,ZT.toZ_add]
    ring

#print axioms cancel_common

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
