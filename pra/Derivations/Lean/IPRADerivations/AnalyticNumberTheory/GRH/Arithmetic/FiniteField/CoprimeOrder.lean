import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Orders

/-! To bound a maximal order it is enough to know that
the product of two coprime orders divides the order of
the product of the two elements. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a b k : PTm n}

theorem left_returns (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] member p d a) (hb : Γ ⊢[PRAAx] member p d b)
    (e : Γ ⊢[PRAAx] power p d H (mul p d H a b) k ≐ one) :
    Γ ⊢[PRAAx] power p d H a (k*order p d H b) ≐ one := by
  have r := power_mul h (bound h a b) k (order p d H b)
  ipra_rw [e,one_power h] at r using [subst_power]
  have s := returns_of_dvd h hb (dvd_of_eq' (Common.pos_of_one_le (order_pos p d H b)) (mul_comm k (order p d H b)))
  ipra_rw [power_product h ha.andE₁ hb.andE₁,s,right_one h (power_lt h _ _)] at r using [subst_mul]
  exact r

theorem product_order_dvd (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] member p d a) (hb : Γ ⊢[PRAAx] member p d b)
    (e : Γ ⊢[PRAAx] gcd (order p d H a) (order p d H b) ≐ one) :
    Γ ⊢[PRAAx] dvd (order p d H a*order p d H b) (order p d H (mul p d H a b)) := by
  have u := (cycle h (closed h ha hb)).andE₂
  have v := u
  ipra_rw [comm h a b] at v using [subst_power,subst_order]
  have sa := Common.pos_of_one_le (order_pos (Γ := Γ) p d H a)
  have sb := Common.pos_of_one_le (order_pos (Γ := Γ) p d H b)
  have l := divisible h ha (left_returns h ha hb u)
  have r := divisible h hb (left_returns h hb ha v)
  ipra_rw [comm h b a] at r using [subst_order]
  refine OrderProduct.mul_dvd_of_coprime sa sb ?_ ?_ e
  · exact dvd_of_coprime_pair sa l (dvd_of_eq' sa (mul_comm _ _)) (gcd_comm_one sb e)
  · exact dvd_of_coprime_pair sb r (dvd_of_eq' sb (mul_comm _ _)) e

#print axioms left_returns
#print axioms product_order_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
