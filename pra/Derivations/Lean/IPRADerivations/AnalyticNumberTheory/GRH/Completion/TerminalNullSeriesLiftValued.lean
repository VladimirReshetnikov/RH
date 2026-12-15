import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPowered

/-! Reading the p-adic price of a single coefficient suffices to
construct a quotient paying the charge, even for a nonunit pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open PolynomialBisection (zle_congr)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalNormalForm (wellFormed)
open RationalPrimeValuation (value value_multiply value_of_representation)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalSupMetric (numeratorOf)
open Valuation (val)
open ValuationMul (val_congr val_one)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def priceFits (p V D I g z c y : PTm n) :=
  le one (pw p c * z) ⋏ le g (V*I + V*D*c) ⋏
    le (val p (pw p c * z)) (val p (zabs (numeratorOf y)))

theorem priced_series_factor (p V D I g z c y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] integral p y)
    (form : Γ ⊢[PRAAx] wellFormed y) (fit : Γ ⊢[PRAAx] priceFits p V D I g z c y) :
    Γ ⊢[PRAAx] seriesFactor p V D I g z c (unitWeight y (pw p c * z)) y := by
  exact .andI (RationalPrimeDivisibility.unit_weight_integral p y _ hp form hy fit.andE₁ fit.andE₂.andE₂)
    (.andI fit.andE₂.andE₁ (RationalNaturalFractions.unit_weight_cancel y _ fit.andE₁ form))

#print axioms priced_series_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
