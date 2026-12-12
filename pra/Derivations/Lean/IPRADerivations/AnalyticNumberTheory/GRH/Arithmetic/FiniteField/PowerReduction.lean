import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Period

/-! Reduce exponents by the computed order of a residue.
The remainder gives the unique slot among the powers
strictly before the first return. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a i j : PTm n}

theorem order_pos (p d H a : PTm n) : Γ ⊢[PRAAx] le one (order p d H a) :=
  Common.one_le_succ _

theorem power_mul (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) (i j : PTm n) :
    Γ ⊢[PRAAx] power p d H a (i*j) ≐ power p d H (power p d H a i) j := by
  ipra_induct j using [subst_power]
  · ipra_rw [mul_zero,initial,initial] using [subst_power]
  · ipra_step [ih] with [h,ha] using [subst_power,subst_valid]
    ipra_rw [mul_succ,power_add h ha,ih,advance] using [subst_power,subst_mul]

theorem one_power (h : Γ ⊢[PRAAx] valid p d H) (i : PTm n) :
    Γ ⊢[PRAAx] power p d H one i ≐ one := by
  ipra_induct i using [subst_power]
  · exact initial _ _ _ _
  · ipra_step [ih] with [h] using [subst_valid,subst_power]
    exact (advance _ _ _ _ _).eqTrans ((right_one h (power_lt h _ _)).eqTrans ih)

theorem reduce (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) (i : PTm n) :
    Γ ⊢[PRAAx] power p d H a i ≐ power p d H a (rem i (order p d H a)) := by
  have e := (div_mod_at (Γ := Γ) (x := i) (Common.pos_of_one_le (order_pos p d H a))).andE₁
  have r := power_add h ha.andE₁ (order p d H a*quo i (order p d H a)) (rem i (order p d H a))
  ipra_rw [e.eqSymm,power_mul h ha.andE₁,(cycle h ha).andE₂,one_power h] at r using [subst_power,subst_mul]
  exact r.eqTrans (left_one h (power_lt h _ _))

theorem divisible (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (e : Γ ⊢[PRAAx] power p d H a i ≐ one) : Γ ⊢[PRAAx] rem i (order p d H a) ≐ zero := by
  have hi := (div_mod_at (Γ := Γ) (x := i) (Common.pos_of_one_le (order_pos p d H a))).andE₂
  have r := (reduce h ha i).eqSymm.eqTrans e
  ipra_cases (lt_or_le zero (rem i (order p d H a))) as [pos,z] with [hi,r]
  · exact le_lt_absurd _ (minimal _ _ _ _ _ pos r) hi
  · exact le_antisymm z (zero_le _)

theorem distinct (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (order p d H a)) :
    Γ ⊢[PRAAx] neg (power p d H a i ≐ power p d H a j) := by
  ipra_enter [e] with [h,ha,ij,hj]
  have k := minimal _ _ _ _ _ (Common.one_le_monus_of_lt _ _ ij) (repeat_gap h ha (le_of_lt ij) e)
  exact le_lt_absurd _ (le_trans k (Common.monus_le_self _ _)) hj

#print axioms power_mul
#print axioms reduce
#print axioms divisible
#print axioms distinct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
