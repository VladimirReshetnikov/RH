import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetResidue

/-! Comparing with an integral multiple of the slot factorial suffices at the factorial's valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (factorialTerms)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalJetChain (pairing multiply_at)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalPrimeValuation (subst_nonzero subst_value)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalArithmetic (multiply multiply_guard)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Valuation (val)
local notation "ν" => RationalPrimeValuation.value
open RationalNormalForm (denominator_positive)
open RationalArithmetic (add negative)
open RationalRepresentations (represents_add represents_self)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_add sDivisible_congr
  sDivisible_mono sDivisible_multiply sDivisible_zero_exp sDivisible_normalize sDivisible_congr_exp)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open ValuationAdd (le_val_of_dvd dvd_of_le_val)

variable {Γ : List (Fm PTm 1)}

theorem price_of_multiple (p d k x y : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] integral p y)
    (prec : Γ ⊢[PRAAx] le (val p d) k)
    (h : Γ ⊢[PRAAx] agreesAt p k x (multiply (natCode d) y)) :
    Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat (val p d)) (ν p x) := by
  have a := dvd_of_le_val hp.andE₁ (le_refl (val p d))
  have b := sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
    (dvd_congr (zabs_ofNat _).eqSymm a)
  exact price_of_residue _ _ _ _ hp hx (sDivisible_mono hp prec h)
    (sDivisible_congr_exp _ _ (add_zero _) (sDivisible_multiply hp b (sDivisible_zero_exp hy)))

#print axioms price_of_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
