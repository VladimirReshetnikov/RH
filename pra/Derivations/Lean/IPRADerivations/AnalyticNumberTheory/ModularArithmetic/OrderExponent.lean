import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderMaximum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # The maximal order is an exponent for all units

For any prime p, combine the p-part of one order with the prime-to-p
part of the maximum. The resulting order is still bounded by the
maximum. Cancelling the common cofactor gives the valuation bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open Primes (prime)
open Valuation (val cof_eq cof_eq_succ_pred cof_not_dvd pw_val_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem order_coprime_factors_le (N a b r s t u : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (ha : Γ ⊢[PRAAx] gcd a N ≐ one)
    (hb : Γ ⊢[PRAAx] gcd b N ≐ one) (hr : Γ ⊢[PRAAx] le one r)
    (ht : Γ ⊢[PRAAx] le one t)
    (x : Γ ⊢[PRAAx] ord a N ≐ r * s) (y : Γ ⊢[PRAAx] ord b N ≐ t * u)
    (cop : Γ ⊢[PRAAx] gcd s u ≐ one) :
    Γ ⊢[PRAAx] le (s*u) (ord (maximalUnit N) N) := by
  have pos := Euler.N_pos hN
  have A := OrderOfPower.cop_power (Euler.pos_of_cop hN ha) ha pos r
  have B := OrderOfPower.cop_power (Euler.pos_of_cop hN hb) hb pos t
  have f := order_factor N a r s hN ha hr x
  have g := order_factor N b t u hN hb ht y
  have eq := OrderProduct.ord_mul_coprime (Euler.pos_of_cop hN A) (Euler.pos_of_cop hN B)
    A B pos ((congrGcd f g).eqTrans cop)
  exact le_congr (eq.eqTrans (congrMul f g)) (.eqRefl _)
    (order_le_maximal _ _ hN (Euler.cop_mul hN A B))

theorem order_valuation_le (N a p : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (ha : Γ ⊢[PRAAx] gcd a N ≐ one) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (val p (ord a N)) (val p (ord (maximalUnit N) N)) := by
  let b := maximalUnit N
  have hb := (maximal_unit_spec N hN).andE₂
  have A : Γ ⊢[PRAAx] ord a N ≐ succ (pred (ord a N)) := Common.succ_pos _
  have B : Γ ⊢[PRAAx] ord b N ≐ succ (pred (ord b N)) := Common.succ_pos _
  have r := cof_eq_succ_pred hp.andE₁ A
  have u := cof_eq_succ_pred hp.andE₁ B
  have s := pw_val_pos (m := ord a N) hp.andE₁
  have t := pw_val_pos (m := ord b N) hp.andE₁
  have cop := gcd_prime hp (cof_not_dvd hp.andE₁ B)
  have sep := gcd_comm_one s (Totient.coprime_pow u (gcd_comm_one u cop) (val p (ord a N)))
  have bound := order_coprime_factors_le N a b _ _ _ _ hN ha hb (Common.one_le_of_pos r)
    (Common.one_le_of_pos t) ((cof_eq hp.andE₁).eqTrans (mul_comm _ _)) (cof_eq hp.andE₁) sep
  have h := Common.mul_cancel_le (Common.one_le_of_pos u)
    (le_congr (mul_comm _ _) ((cof_eq hp.andE₁).eqTrans (mul_comm _ _)) bound)
  ipra_cases (lt_or_le (val p (ord b N)) (val p (ord a N))) as [bad,ok] with [h,hp]
  · exact le_lt_absurd _ h (WeightedMangoldt.pw_lt_exp hp.andE₁ bad)
  · exact ok

theorem order_dvd_maximal (N a : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (ha : Γ ⊢[PRAAx] gcd a N ≐ one) :
    Γ ⊢[PRAAx] dvd (ord a N) (ord (maximalUnit N) N) := by
  refine BinomialLcm.dvd_of_all_val_le (Common.succ_pos _) (Common.succ_pos _) ?_
  ipra_enter [hp] with [hN] using [subst_ord,subst_maximalUnit]
  exact order_valuation_le _ _ _ hN (Euler.shift_cop ha).wk (Valuation.prime_of_isP hp)

theorem maximal_unit_exponent (N a : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (ha : Γ ⊢[PRAAx] gcd a N ≐ one) :
    Γ ⊢[PRAAx] rem (pw a (ord (maximalUnit N) N)) N ≐ one :=
  (OrderDivides.pow_of_order_dvd ha (Euler.N_pos hN) (order_dvd_maximal N a hN ha)).eqTrans
    (Euler.rem_small hN hN)

#print axioms order_coprime_factors_le
#print axioms order_valuation_le
#print axioms order_dvd_maximal
#print axioms maximal_unit_exponent

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
