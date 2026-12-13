import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPowered
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedValuation

/-! An integral rational admits exact division by any positive integer
whose p-adic valuation is bounded by that of the reduced numerator. -/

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

theorem quotient_integral (p y s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] integral p y) (hs : Γ ⊢[PRAAx] le one s)
    (hv : Γ ⊢[PRAAx] le (val p s) (val p (zabs (numeratorOf y)))) :
    Γ ⊢[PRAAx] integral p (unitWeight y s) := by
  apply TerminalIndexedValuation.integral_of_nonnegative _ _ hp (multiply_guard _ _)
  ipra_enter [h] with [hp,hy,hs,hv]
  let t := normalize (ZT.ofNat one) s
  have h₁ := value_of_representation p t s (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one)) hs (normalize_preserves_value _ _ hs)
  have prod := value_multiply p y t hp (TerminalIndexedFactors.factors y t h).andE₁ h₁.andE₁
  have d := denominator_valuation_zero p y hp hy
  have a := (val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
  have q : _ ⊢[PRAAx] zle (ZT.ofNat zero) (RationalPrimeValuation.value p y +
      (⟨val p (zabs (ZT.ofNat one)),val p s⟩ : ZT n)) :=
    le_congr ((zero_add _).eqTrans ((congrAdd d (.eqRefl _)).eqTrans (zero_add _))).eqSymm
      ((add_zero _).eqTrans ((congrAdd (.eqRefl _) a).eqTrans (add_zero _))).eqSymm hv
  refine zle_congr rfl ?_ q
  rw [ZT.toZ_eq prod.andE₂,ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq h₁.andE₂]

#print axioms quotient_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
