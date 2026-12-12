import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorAction

/-! Power laws in the monic quotient. These supply the
period of the shift even when the modulus has many factors. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a : PTm n}

theorem act_right_one (h : Γ ⊢[PRAAx] ring p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] mul p d H a one ≐ a :=
  (act_comm h _ _).eqTrans (act_one h ha)

theorem pow_bound (h : Γ ⊢[PRAAx] ring p d H) (a i : PTm n) :
    Γ ⊢[PRAAx] lt (power p d H a i) (pw p d) := by
  ipra_cases (zero_or_succ i) as [z,s] with [h]
  · ipra_rw [z,initial] using [subst_power]
    exact unit_lt h
  · ipra_rw [s,advance] using [subst_power]
    exact act_lt h _ _

theorem pow_sum (h : Γ ⊢[PRAAx] ring p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) (i j : PTm n) :
    Γ ⊢[PRAAx] power p d H a (i+j) ≐ mul p d H (power p d H a i) (power p d H a j) := by
  ipra_induct j using [subst_power,subst_mul]
  · ipra_rw [add_zero,initial] using [subst_power,subst_mul]
    exact (act_right_one h (pow_bound h _ _)).eqSymm
  · ipra_step [ih] with [h,ha] using [subst_power,subst_mul,subst_ring]
    ipra_rw [add_succ,advance,ih,advance] using [subst_power,subst_mul]
    exact act_assoc h (pow_bound h _ _) (pow_bound h _ _) ha

theorem pow_mul (h : Γ ⊢[PRAAx] ring p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) (i j : PTm n) :
    Γ ⊢[PRAAx] power p d H a (i*j) ≐ power p d H (power p d H a i) j := by
  ipra_induct j using [subst_power]
  · ipra_rw [mul_zero,initial,initial] using [subst_power]
  · ipra_step [ih] with [h,ha] using [subst_power,subst_ring]
    ipra_rw [mul_succ,pow_sum h ha,ih,advance] using [subst_power,subst_mul]

theorem unit_pow (h : Γ ⊢[PRAAx] ring p d H) (i : PTm n) :
    Γ ⊢[PRAAx] power p d H one i ≐ one := by
  ipra_induct i using [subst_power]
  · exact initial _ _ _ _
  · ipra_step [ih] with [h] using [subst_ring,subst_power]
    exact (advance _ _ _ _ _).eqTrans ((act_right_one h (pow_bound h _ _)).eqTrans ih)

theorem period_of_power (h : Γ ⊢[PRAAx] ring p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (u : Γ ⊢[PRAAx] power p d H a d ≐ one) (j : PTm n) :
    Γ ⊢[PRAAx] power p d H (power p d H a j) d ≐ one := by
  refine (pow_mul h ha j d).eqSymm.eqTrans ?_
  ipra_rw [mul_comm j d,pow_mul h ha,u] using [subst_power]
  exact unit_pow h _

#print axioms pow_bound
#print axioms pow_mul
#print axioms period_of_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
