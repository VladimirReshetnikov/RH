import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Maximum
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.CoprimeOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm

/-! Combine an arbitrary prime-power part of one order with
the complementary part of another. Their product cannot exceed
the order of the selected word. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open Valuation (val cof_eq cof_eq_succ_pred cof_not_dvd pw_val_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a b r s t u : PTm n}

theorem mix_orders (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] member p d a) (hb : Γ ⊢[PRAAx] member p d b)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] le one s)
    (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (x : Γ ⊢[PRAAx] order p d H a ≐ r*s) (y : Γ ⊢[PRAAx] order p d H b ≐ t*u)
    (cop : Γ ⊢[PRAAx] gcd s u ≐ one) :
    Γ ⊢[PRAAx] le (s*u) (order p d H (maximal p d H)) := by
  have A := power_mem h ha r
  have B := power_mem h hb t
  have z : Γ ⊢[PRAAx] gcd (order p d H (power p d H a r)) (order p d H (power p d H b t)) ≐ one := by
    ipra_rw [order_factor h ha hr hs x,order_factor h hb ht hu y]
    exact cop
  have k := product_order_dvd h A B z
  unfold dvd at k
  ipra_rw [order_factor h ha hr hs x,order_factor h hb ht hu y] at k
  exact le_trans (dvd_le' (Common.pos_of_one_le (Common.one_le_mul _ _ hs hu)) k
    (Common.pos_of_one_le (order_pos _ _ _ _))) (maximum h (closed h A B)).andE₂

theorem part_bound (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    {q : PTm n} (hq : Γ ⊢[PRAAx] Primes.prime q) :
    Γ ⊢[PRAAx] le (pw q (val q (order p d H a))) (pw q (val q (order p d H (maximal p d H)))) := by
  have hm := maximal_mem h
  have A := Common.pos_of_one_le (order_pos (Γ := Γ) p d H a)
  have B := Common.pos_of_one_le (order_pos (Γ := Γ) p d H (maximal p d H))
  have X := cof_eq_succ_pred hq.andE₁ A
  have Y := cof_eq_succ_pred hq.andE₁ B
  have S := pw_val_pos (m := order p d H a) hq.andE₁
  have T := pw_val_pos (m := order p d H (maximal p d H)) hq.andE₁
  have cop := gcd_prime hq (cof_not_dvd hq.andE₁ B)
  have w := gcd_comm_one S (Totient.coprime_pow Y (gcd_comm_one Y cop) (val q (order p d H a)))
  have j := mix_orders h ha hm (Common.one_le_of_pos X) (Common.one_le_of_pos S)
    (Common.one_le_of_pos T) (Common.one_le_of_pos Y)
    ((cof_eq hq.andE₁).eqTrans (mul_comm _ _)) (cof_eq hq.andE₁) w
  exact Common.mul_cancel_le (Common.one_le_of_pos Y)
    (le_congr (mul_comm _ _) ((cof_eq hq.andE₁).eqTrans (mul_comm _ _)) j)

#print axioms mix_orders
#print axioms part_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
