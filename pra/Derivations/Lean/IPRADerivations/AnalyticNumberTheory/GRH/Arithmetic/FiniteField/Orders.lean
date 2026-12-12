import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Frobenius
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderProduct

/-! Order arithmetic in the polynomial field. Taking a power
by a divisor of the order removes exactly that divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a b r s : PTm n}

theorem returns_of_dvd (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (e : Γ ⊢[PRAAx] dvd (order p d H a) r) : Γ ⊢[PRAAx] power p d H a r ≐ one := by
  refine (reduce h ha r).eqTrans ?_
  unfold dvd at e
  ipra_rw [e,initial] using [subst_power]

theorem order_factor (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] le one s)
    (e : Γ ⊢[PRAAx] order p d H a ≐ r*s) :
    Γ ⊢[PRAAx] order p d H (power p d H a r) ≐ s := by
  refine le_antisymm (minimal _ _ _ _ _ hs ?_) (Common.mul_cancel_le hr ?_)
  · ipra_rw [← power_mul h ha.andE₁,e.eqSymm] using [subst_power]
    exact (cycle h ha).andE₂
  · refine le_congr e (.eqRefl _) (minimal _ _ _ _ _ (Common.one_le_mul _ _ hr (order_pos p d H (power p d H a r))) ?_)
    ipra_rw [power_mul h ha.andE₁] using [subst_power]
    exact (cycle h (power_mem h ha r)).andE₂

theorem power_product (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) (k : PTm n) :
    Γ ⊢[PRAAx] power p d H (mul p d H a b) k ≐
      mul p d H (power p d H a k) (power p d H b k) := by
  ipra_induct k using [subst_power,subst_mul]
  · ipra_rw [initial,initial,initial] using [subst_power,subst_mul]
    exact (left_one h (identity h).andE₁).eqSymm
  · ipra_step [ih] with [h,ha,hb] using [subst_power,subst_mul,subst_valid]
    ipra_rw [advance,ih,advance,advance] using [subst_mul]
    refine (assoc h (power_lt h _ _) (power_lt h _ _) (bound h _ _)).eqTrans ?_
    refine Prf.eqTrans ?_ (assoc h (power_lt h _ _) ha (bound h _ _)).eqSymm
    ipra_rw [← assoc h (power_lt h _ _) ha hb,comm h _ (Syn.shift a),
      assoc h ha (power_lt h _ _) hb] using [subst_mul]

#print axioms returns_of_dvd
#print axioms order_factor
#print axioms power_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
