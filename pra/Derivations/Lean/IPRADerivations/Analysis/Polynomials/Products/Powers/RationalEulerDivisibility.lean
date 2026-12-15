import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalEulerPower
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-! # Divisibility of a coefficient of a prime-power polynomial power

For a p-integral polynomial A the coefficient of degree k > 0 in
A^(p^e) is divisible by p^c whenever v_p(k) + c ≤ e. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalEulerProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalPolynomialPrimeIntegral (coefficients subst_coefficients)
open RationalPrimeDivisibility (clears clears_iff euler_valuation)
open RationalPolynomialPowers (power)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize subst_integral)
open Valuation (val)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mark_word_integral (p A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) :
    Γ ⊢[PRAAx] coefficients p (markWord A N) (succ N) := by
  unfold coefficients
  ipra_enter [hi] with [hp,ha] using [Fermat.subst_prime,subst_entry,subst_markWord,subst_coefficients]
  ipra_rw [mark_word_at _ _ _ hi] using [subst_integral]
  exact integral_multiply _ _ _ hp (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))
    (RationalPolynomialPrimeIntegral.read _ _ _ _ ha hi)

theorem marked_integral (p A N K k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] integral p (entry (markedPower A N K K) k) := by
  have step : Γ ⊢[PRAAx] le (pred K) K := by
    ipra_cases (zero_or_succ K) as [hz,hs]
    · ipra_rw [hz,pred_zero]
      exact le_refl _
    exact le_congr (.eqRefl _) hs.eqSymm (le_succ_self _)
  have pr := RationalPolynomialPrimeIntegral.integral_prefix p A N K (pred K) hp ha step
  have h := RationalPolynomialPrimeIntegral.integral_product _ _ _ _ _ hp pr (mark_word_integral _ _ _ hp ha)
  exact RationalPolynomialPrimeIntegral.read _ _ _ _ h (Common.lt_succ_of_le (le_trans hk (le_add_left _ _)))

#print axioms mark_word_integral
#print axioms marked_integral

theorem power_clears (p e A N k c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (hk : Γ ⊢[PRAAx] le k N) (pos : Γ ⊢[PRAAx] le one k)
    (low : Γ ⊢[PRAAx] le (val p k + c) e) :
    Γ ⊢[PRAAx] clears p c (entry (power A N (pw p e)) k) := by
  let q := pw p e
  have hq := Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp.andE₁) e)
  have hl := le_trans hk (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right N hq))
  have id := power_euler A N q k hk hl
  have ok := marked_integral p A N q k hp ha hk
  refine (clears_iff _ _ _ hp).iffMpr ?_
  ipra_enter [nz] with [hp,hq,pos,id,ok,low]
  have b := euler_valuation p k q _ _ hp pos hq nz ok id
  ipra_rw [RationalPrimeValuation.val_prime_power p e hp] at b
  ipra_le sl b + sl low

theorem mixed_power_clears (p e A N k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (hk : Γ ⊢[PRAAx] le k N) (mixed : Γ ⊢[PRAAx] neg (dvd (pw p e) k)) :
    Γ ⊢[PRAAx] clears p one (entry (power A N (pw p e)) k) := by
  have pos : Γ ⊢[PRAAx] le one k := by
    ipra_cases (zero_or_succ k) as [z,s] with [mixed]
    · ipra_rw [z] at mixed
      exact .botE _ (mixed.impE (rem_zero _))
    exact Order.zero_lt_of_eq_succ s
  apply power_clears _ _ _ _ _ _ hp ha hk pos
  ipra_cases (lt_or_le (val p k) e) as [t,h] with [hp,mixed]
  · exact le_congr (succ_eq_add_one _) (.eqRefl _) t
  exact .botE _ (mixed.impE (ValuationAdd.dvd_of_le_val hp.andE₁ h))

#print axioms power_clears
#print axioms mixed_power_clears

end LeanProofs.IPRA.Analysis.RationalEulerProduct
