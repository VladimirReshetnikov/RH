import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorClearing
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter

/-! # Detecting integrality from a cleared power congruence

A factor p^r on the numerator side costs r digits. If the denominator
were divisible by p, its D-th power would vanish modulo p^(r+1) for
r < D. The comparison then contradicts reducedness. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_iff_of_dvd_sub)
open ModularArithmetic (prime_not_dvd_power)
open PrimePowerCancellation (prime_dvd_of_small_factor)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k r D y : PTm n}

theorem integral_of_power_congruence (z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] lt r k) (hD : Γ ⊢[PRAAx] lt r D)
    (hy : Γ ⊢[PRAAx] wellFormed y)
    (eq : Γ ⊢[PRAAx] rem (pw p r * pw (residue (pw p k) y) D) (pw p k) ≐
      rem (pw (denominatorOf y) D * z) (pw p k)) :
    Γ ⊢[PRAAx] integral p y := by
  let a := residue (pw p k) y
  let b := denominatorOf y
  have pos := le_trans Common.one_le_two hp.andE₁
  have diff := pair_difference_multiple (pw p k) (fstT y) (pw_one_le pos k)
  have div := Common.dvd_pw p (le_trans (Common.one_le_succ r) hk)
  have num := dvd_zabs_iff_of_dvd_sub (prime_eq_succ_pred hp) (dvd_trans_all div diff)
  have low := Common.pw_dvd_of_le p hk
  have read : Γ ⊢[PRAAx] rem (pw p r * pw a D) (pw p (succ r)) ≐
      rem (pw b D * z) (pw p (succ r)) :=
    (rem_rem_of_dvd low).eqSymm.eqTrans ((rem_of_eq eq).eqTrans (rem_rem_of_dvd low))
  change Γ ⊢[PRAAx] neg (dvd p b)
  ipra_enter [bad] with [hp,hD,hy,pos,num,read]
  have db : _ ⊢[PRAAx] dvd (pw p D) (pw b D) :=
    dvd_of_multiple ((congrAp2 powF (.eqRefl D) (factor_of_dvd bad)).eqTrans (pw_mul_bases _ _ _))
  have hit := read.eqTrans (dvd_mul_all z (dvd_trans_all (Common.pw_dvd_of_le p hD) db))
  have power := prime_dvd_of_small_factor p (succ r) (pw p r) (pw a D)
    hp (pw_one_le pos r) (pw_lt_pw_exp hp.andE₁ (le_refl _)) hit
  refine (prime_not_dvd_power p a D hp (.impI ?_)).impE power
  exact (Common.not_dvd_one hp.wk.andE₁).impE (dvd_congr hy.wk.andE₂.andE₂
    (gcd_greatest_of_dvd (num.wk.andE₁.impE .hyp0) bad.wk))

#print axioms integral_of_power_congruence

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
