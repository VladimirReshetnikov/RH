import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRotation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorRoot

/-! In the cyclic quotient the class of X^j has period
dividing m. For j < m its word needs no reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p m H j : PTm n}

theorem x_shift (h : Γ ⊢[PRAAx] ring p m H) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] power p m H (xw p one) j ≐ xw p j := by
  ipra_induct_upto j using [subst_power,subst_xw]
  · exact (initial _ _ _ _).eqTrans (xw_zero_eq _).eqSymm
  · ipra_step [ih,hi] with [h,hj] using [subst_power,subst_xw,subst_ring]
    have u := lt_of_le_of_lt hi hj
    refine (advance _ _ _ _ _).eqTrans ?_
    ipra_rw [ih,act_comm h] using [subst_mul]
    exact (rmod_congr_arg (xw_succ h.andE₁ (lt_of_lt_of_le u (fits _)))).eqTrans
      (rmod_low h.andE₁ h.andE₂.andE₂ (fits _) (full_lt_width h.andE₁ (zero_lt_pw (positive h) _) u))

theorem turn (h : Γ ⊢[PRAAx] ring p m (monus p one)) :
    Γ ⊢[PRAAx] rmod p (width m) m (monus p one) (xw p m) ≐ one := by
  have hp := positive h
  have a := h.andE₂.andE₂
  have w := room (Γ := Γ) m
  have u := lt_of_lt_of_le (unit_lt h) (pw_le_pw_exp hp (fits m))
  refine (rmod_congr_arg (cyclic_step h.andE₁ h.andE₂.andE₁ w).eqSymm).eqTrans ?_
  refine (red_add h.andE₁ a (fits m) (full_lt_width h.andE₁ a w) u).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (red_self h.andE₁ a w)
    (rmod_low h.andE₁ a (fits m) (unit_lt h))).eqTrans ?_
  exact (padd_comm _ _ hp _ _).eqTrans (padd_zero_right _ _ hp u)

theorem turn_power (h : Γ ⊢[PRAAx] ring p m (monus p one)) :
    Γ ⊢[PRAAx] power p m (monus p one) (xw p one) m ≐ one := by
  have a := Common.pos_of_one_le h.andE₂.andE₁
  have b : Γ ⊢[PRAAx] lt (pred m) m := le_congr a (.eqRefl _) (le_refl m)
  have u := advance (Γ := Γ) p m (monus p one) (xw p one) (pred m)
  ipra_rw [a.eqSymm,x_shift h b,act_comm h] at u using [subst_mul,subst_power]
  refine u.eqTrans ((rmod_congr_arg (xw_succ h.andE₁ (le_trans (Order.succ_le_succ b) (room m)))).eqTrans ?_)
  exact (rmod_congr_arg (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
    (congrAp2 powF a.eqSymm (.eqRefl p))))).eqTrans (turn h)

theorem period (h : Γ ⊢[PRAAx] ring p m (monus p one))
    (hj : Γ ⊢[PRAAx] le one j) (jm : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] power p m (monus p one) (xw p j) m ≐ one := by
  have u := full_lt_width h.andE₁ (zero_lt_pw (positive h) one) (lt_of_le_of_lt hj jm)
  have t := period_of_power h u (turn_power h) j
  ipra_rw [x_shift h jm] at t using [subst_power]
  exact t

#print axioms x_shift
#print axioms turn_power
#print axioms period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
