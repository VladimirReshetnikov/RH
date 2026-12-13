import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftNetwork

/-! A linear test on the grade, pairing valuation and coefficient
valuation. It avoids any division or guessed valuation charge. -/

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

def weightedBudget (p V D I g z y : PTm n) :=
  le one z ⋏ le (val p z) (val p (zabs (numeratorOf y))) ⋏
    le (g + V*D*val p z) (V*I + V*D*val p (zabs (numeratorOf y)))

ipra_subst weightedBudget [FactorVector.subst_val,Foundations.GapDecision.subst_zabs,RationalSupMetric.subst_numeratorOf]

theorem weighted_budget_fits (p V D I g z y : PTm n)
    (h : Γ ⊢[PRAAx] weightedBudget p V D I g z y) :
    Γ ⊢[PRAAx] budgetFits p V D I g z y := by
  have e := (eq_add_of_le h.andE₂.andE₁).eqTrans (add_comm _ _)
  have f := (congrMul (.eqRefl (V*D)) e).eqTrans (mul_add _ _ _)
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (le_of_add_le_add_right
    (le_congr (.eqRefl _) ((congrAdd (.eqRefl (V*I)) f).eqTrans (add_assoc _ _ _).eqSymm) h.andE₂.andE₂)))

#print axioms weighted_budget_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
