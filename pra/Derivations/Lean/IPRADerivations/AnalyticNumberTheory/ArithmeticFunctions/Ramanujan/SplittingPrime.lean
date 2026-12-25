import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimitiveDivisor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA

/-! # A computed splitting prime above an arbitrary floor

Including F! in the base excludes every prime up to F. The order of
the base is exactly P, so Fermat gives the positive stride (q−1)/P. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n}

def splittingBase (P F : PTm n) := fact F * P * threshold P
def splittingPrime (P F : PTm n) := primitivePrime (splittingBase P F) P

ipra_subst splittingBase [fact,subst_ap2,subst_threshold]
ipra_subst splittingPrime [subst_primitivePrime,subst_splittingBase]

theorem splitting_prime (F : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    let q := splittingPrime P F
    let h := quo (pred q) P
    Γ ⊢[PRAAx] prime q ⋏ lt F q ⋏ le one h ⋏ (pred q ≐ h*P) ⋏ neg (dvd q P) := by
  intro q h
  let B := splittingBase P F
  have fit : Γ ⊢[PRAAx] le (threshold P) B :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_mul _ _
      (Primes.factorial_positive F) hp))
  have base : Γ ⊢[PRAAx] dvd P B := dvd_mul_all _ (dvd_of_multiple (mul_comm _ _))
  have spec := primitive_prime hp fit base
  have hq : Γ ⊢[PRAAx] prime q := spec.andE₁
  have miss : Γ ⊢[PRAAx] neg (dvd q B) := spec.andE₂.andE₁
  have big : Γ ⊢[PRAAx] lt F q := by
    ipra_rcases lt_or_le F q as yes | small with [hq,miss]
    · exact yes
    have factored := Primes.factorial_quotient q F (le_of_lt hq.andE₁) small
    exact .botE _ (miss.impE (dvd_mul_all _ (dvd_mul_all _ (dvd_of_multiple factored.eqSymm))))
  have cop := Gcd.coprime_symm (gcd_prime hq miss)
  have div := Order.order_dvd_of_pow cop (prime_eq_succ_pred hq) (RSA.fermat_unit_at hq miss)
  have eq : Γ ⊢[PRAAx] pred q ≐ h*P :=
    (factor_of_dvd (dvd_congr_left spec.andE₂.andE₂ div)).eqTrans (mul_comm _ _)
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) eq (Common.one_le_pred hq.andE₁))
  exact .andI hq (.andI big (.andI pos (.andI eq
    (.impI (miss.wk.impE (dvd_trans_all .hyp0 base.wk))))))

#print axioms subst_splittingBase
#print axioms subst_splittingPrime
#print axioms splitting_prime

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PowerTest
