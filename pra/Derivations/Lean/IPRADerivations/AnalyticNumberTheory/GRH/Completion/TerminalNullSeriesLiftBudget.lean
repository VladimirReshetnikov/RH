import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftValued

/-! Spend all available powers of p after paying for a pairing. No
prior choice of a charge is needed. -/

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

def spare (p z y : PTm n) := monus (val p (zabs (numeratorOf y))) (val p z)
ipra_subst spare [FactorVector.subst_val,Foundations.GapDecision.subst_zabs,RationalSupMetric.subst_numeratorOf]

def budgetFits (p V D I g z y : PTm n) :=
  le one z ⋏ le (val p z) (val p (zabs (numeratorOf y))) ⋏
    le g (V*I + V*D*spare p z y)

theorem budget_pays (p V D I g z y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (fit : Γ ⊢[PRAAx] budgetFits p V D I g z y) :
    Γ ⊢[PRAAx] priceFits p V D I g z (spare p z y) y := by
  let c := spare p z y
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) c
  have ev := (ValuationMul.val_mul hp pos (Common.pos_of_one_le fit.andE₁)).eqTrans
    ((congrAdd (RationalPrimeValuation.val_prime_power p c hp) (.eqRefl _)).eqTrans
      ((add_comm c (val p z)).eqTrans (eq_add_of_le fit.andE₂.andE₁).eqSymm))
  exact .andI (Common.one_le_mul _ _ (Order.zero_lt_of_eq_succ pos) fit.andE₁)
    (.andI fit.andE₂.andE₂ (le_congr ev.eqSymm (.eqRefl _) (le_refl _)))

#print axioms budget_pays

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
