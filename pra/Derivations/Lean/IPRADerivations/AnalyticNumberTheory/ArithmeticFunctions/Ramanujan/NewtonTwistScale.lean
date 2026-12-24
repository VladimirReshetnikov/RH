import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistProduct

/-! # Binary size of the positive twist product at a larger scale

The modulus and the twist count need only fit separate power bounds.
This avoids a separate estimate for their sum at every application. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t x a b : PTm n}

theorem charge_at_scale (hN : Γ ⊢[PRAAx] le (num 6) N) (hx : Γ ⊢[PRAAx] le (num 4) x)
    (small : Γ ⊢[PRAAx] le N (pw x a)) (count : Γ ⊢[PRAAx] le t (pw x a))
    (room : Γ ⊢[PRAAx] le (succ (succ a*num 27)) b) :
    Γ ⊢[PRAAx] le one (charge N t) ⋏ le (charge N t) (pw two (pw x b)) := by
  have bound := charge_bounds t hN
  refine .andI bound.andE₁ (le_trans bound.andE₂ (pw_le_pw_exp Common.one_le_two ?_))
  have pos := le_trans (Common.one_le_succ _) hx
  have three := le_trans (le_succ_self (num 3)) hx
  have tail := le_trans (show Γ ⊢[PRAAx] le (num 3) (num 6) by ipra_le 3) (le_trans hN small)
  have sum := Common.add_le_add (Common.add_le_add small count) tail
  have fit : Γ ⊢[PRAAx] le (N+t+num 3) (pw x (succ a)) :=
    le_trans sum (le_congr (by ipra_ring) (pw_succ x a).eqSymm (mul_le_mul_left _ three))
  have high := le_congr (.eqRefl _) (pw_pow x (succ a) (num 27)) (pw_le_pw _ fit)
  exact le_trans (le_congr (mul_comm _ _) (pw_succ x _).eqSymm
    (Common.mul_le_mul high hx)) (pw_le_pw_exp pos room)

#print axioms charge_at_scale

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
