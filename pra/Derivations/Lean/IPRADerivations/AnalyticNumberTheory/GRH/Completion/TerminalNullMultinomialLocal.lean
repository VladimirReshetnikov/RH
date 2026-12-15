import IPRADerivations.Combinatorics.Multinomial.RationalWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainFinite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartEvaluation

/-! The mixed alternative gives divisibility of the actual reduced
numerator, for signed rational direction coefficients integral at p. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
export LeanProofs.IPRA.Combinatorics.Multinomial
  (powers subst_powers weighted subst_weighted powers_zero powers_step powers_pure weighted_pure)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalScalarDeterminantGaussianEmbedding (product product_zero product_succ subst_product)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ power_canonical subst_power)
open RationalSumConstants (multiply_one_right)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_QF subst_sDivisible sDivisible_congr
  sDivisible_normalize sDivisible_zero_exp sDivisible_multiply sDivisible_congr_exp)
open TerminalJetExponential (coefficients subst_coefficients read)
open TerminalLatticeChart (integral_power)
open ValuationMul (not_dvd_one)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem powers_integral (p Z A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p Z N) : Γ ⊢[PRAAx] integral p (powers Z A N) := by
  ipra_induct_upto N (by simp [integral,dvd,neg,Fm.QF]) using [subst_integral,subst_powers]
  · ipra_rw [powers_zero] using [subst_integral]
    exact integral_normalize _ _ _ hp (le_refl _) (not_dvd_one hp.andE₁)
  · ipra_step [ih,hi] with [hp,h] using [Fermat.subst_prime,subst_integral,subst_powers,subst_coefficients]
    ipra_rw [powers_step] using [subst_integral]
    exact integral_multiply _ _ _ hp ih (integral_power _ _ _ hp (read _ _ _ _ h hi))

theorem weighted_divisible (p k Z A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p Z N) (d : Γ ⊢[PRAAx] dvd (pw p k) (multinomial A N)) :
    Γ ⊢[PRAAx] sDivisible p k (weighted Z A N) := by
  have b := sDivisible_normalize hp (le_refl one) (not_dvd_one hp.andE₁)
    (dvd_congr (zabs_ofNat _).eqSymm d)
  exact sDivisible_congr_exp _ _ (add_zero _)
    (sDivisible_multiply hp b (sDivisible_zero_exp (powers_integral _ _ _ _ hp h)))

theorem weighted_valuation (p Z A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p Z N) :
    Γ ⊢[PRAAx] sDivisible p (val p (multinomial A N)) (weighted Z A N) :=
  weighted_divisible _ _ _ _ _ hp h (ValuationAdd.dvd_of_le_val hp.andE₁ (le_refl _))

theorem weighted_local (p e Z A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] totalDegree A N ≐ pw p e)
    (h : Γ ⊢[PRAAx] coefficients p Z N) :
    Γ ⊢[PRAAx] sDivisible p one (weighted Z A N) ⋎
      (pureAt A N (pw p e) (lastPositive A N) ⋏
        weighted Z A N ≐ power (entry Z (lastPositive A N)) (pw p e)) := by
  ipra_cases (multinomial_dichotomy _ _ _ _ hp degree) as [div,pure] with [hp,degree,h]
  · exact .orI₁ (weighted_divisible _ _ _ _ _ hp h (dvd_congr_left (Common.pw_one p).eqSymm div))
  · exact .orI₂ (.andI pure.andE₁ (weighted_pure _ _ _ _ _ degree pure.andE₁ pure.andE₂))

#print axioms powers_integral
#print axioms weighted_divisible
#print axioms weighted_valuation
#print axioms weighted_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
