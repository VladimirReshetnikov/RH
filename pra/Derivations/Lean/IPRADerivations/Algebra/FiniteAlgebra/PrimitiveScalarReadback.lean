import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorClearing
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # Reading rational integrality from a residue vector

One coordinate of the reference vector is prime to `p`. A cleared
comparison at precision `p^k` then detects divisibility of the denominator
even when the clearing factor itself is divisible by `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_iff_of_dvd_sub)
open ModularArithmetic (scalarVector scalar_comparison_at)
open PrimePowerCancellation (cancel_small_scalar)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalPrimeDivisibility (residue pair_difference_multiple)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q c m y U V i : PTm n}

/-- `residue q y` represents the signed numerator. The denominator is
multiplied through before testing the equality, so no inverse is needed. -/
theorem integral_of_primitive_residue (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hq : Γ ⊢[PRAAx] q ≐ pw p k) (hc : Γ ⊢[PRAAx] le one c) (small : Γ ⊢[PRAAx] lt c q)
    (hy : Γ ⊢[PRAAx] wellFormed y) (hi : Γ ⊢[PRAAx] lt i m)
    (hu : Γ ⊢[PRAAx] neg (dvd p (entry U i)))
    (eq : Γ ⊢[PRAAx] scalarVector q m (c * residue q y) U ≐
      scalarVector q m (c * denominatorOf y) V) :
    Γ ⊢[PRAAx] integral p y := by
  have div := dvd_congr hq.eqSymm (Common.dvd_pw p hk)
  have diff := pair_difference_multiple q (fstT y) (le_trans hc (le_of_lt small))
  have num := dvd_zabs_iff_of_dvd_sub (prime_eq_succ_pred hp) (dvd_trans_all div diff)
  have e := cancel_small_scalar p k c (residue q y * entry U i) (denominatorOf y * entry V i)
    hp hc (lt_congr (.eqRefl _) hq small)
    ((congrAp2 remF (mul_assoc _ _ _).eqSymm hq.eqSymm).eqTrans
      ((scalar_comparison_at hi eq).eqTrans (congrAp2 remF (mul_assoc _ _ _) hq)))
  change Γ ⊢[PRAAx] neg (dvd p (denominatorOf y))
  ipra_enter [bad] with [hp,hy,hu,num,e]
  have hit := e.eqTrans (dvd_mul_all _ bad)
  have h := Gcd.gauss (gcd_prime hp hu) (dvd_congr (mul_comm _ _) hit)
  exact (Common.not_dvd_one hp.andE₁).impE (dvd_congr hy.andE₂.andE₂
    (gcd_greatest_of_dvd (num.andE₁.impE h) bad))

/-- A comparison with a common loss of `t` digits needs one further digit. -/
theorem integral_of_primitive_power {t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] lt t k)
    (hy : Γ ⊢[PRAAx] wellFormed y) (hi : Γ ⊢[PRAAx] lt i m)
    (hu : Γ ⊢[PRAAx] neg (dvd p (entry U i)))
    (eq : Γ ⊢[PRAAx] scalarVector (pw p k) m (pw p t * residue (pw p k) y) U ≐
      scalarVector (pw p k) m (pw p t * denominatorOf y) V) :
    Γ ⊢[PRAAx] integral p y :=
  integral_of_primitive_residue hp (le_trans (Common.one_le_succ t) ht) (.eqRefl _)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) t) (pw_lt_pw_exp hp.andE₁ ht) hy hi hu eq

#print axioms integral_of_primitive_residue
#print axioms integral_of_primitive_power

end LeanProofs.IPRA.Algebra.FiniteAlgebra
