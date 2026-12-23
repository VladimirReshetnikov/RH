import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales

/-! # The ramification index and truncation width in an exponential scale

The scale equations imply p + 1 + I = p C. With I ≤ D, they put C
between 2 and p + 1 and bound D by p² − 1. Thus every residue degree
at least two provides a sufficiently large Frobenius power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D I C c : PTm n}

theorem scale_sum (hp : Γ ⊢[PRAAx] le one p)
    (hs : Γ ⊢[PRAAx] scales p D I C) : Γ ⊢[PRAAx] p+one+I ≐ p*C := by
  ipra_lc natEq hs.andE₂.andE₂ + natEq hs.andE₂.andE₁ - 𝔞 C * natEq (eq_add_of_le hp)

theorem two_le_scale (hp : Γ ⊢[PRAAx] le one p)
    (hs : Γ ⊢[PRAAx] scales p D I C) : Γ ⊢[PRAAx] le two C := by
  refine Order.lt_of_mul_lt_mul_left (a := one) (b := C) (c := p) ?_
  exact lt_congr (Common.mul_one_right p).eqSymm (scale_sum hp hs)
    (le_congr (succ_eq_add_one p).eqSymm (.eqRefl _) (le_add_right (p+one) I))

theorem width_lower (hp : Γ ⊢[PRAAx] le one p)
    (hs : Γ ⊢[PRAAx] scales p D I C) : Γ ⊢[PRAAx] le (monus p one) I := by
  have step : Γ ⊢[PRAAx] p*two ≐ monus p one+(p+one) := by
    ipra_lc natEq (eq_add_of_le hp)
  exact le_of_add_le_add_right (le_congr step ((scale_sum hp hs).eqSymm.eqTrans (add_comm _ _))
    (mul_le_mul_left p (two_le_scale hp hs)))

theorem scale_upper (hs : Γ ⊢[PRAAx] scales p D I C) (cut : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] le C (p+one) :=
  le_of_add_le_add_right (le_congr (hs.andE₂.andE₂.eqTrans (add_comm _ _)) (.eqRefl _)
    (add_le_add_left (p+one) cut))

theorem degree_upper (hp : Γ ⊢[PRAAx] le one p)
    (hs : Γ ⊢[PRAAx] scales p D I C) (cut : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] lt D (pw p two) := by
  have up : Γ ⊢[PRAAx] le D (inertDegree p) :=
    le_congr hs.andE₂.andE₁.eqSymm (.eqRefl _) (mul_le_mul_left _ (scale_upper hs cut))
  exact le_congr (.eqRefl _) ((inert_square_of_pos p hp).eqTrans (Common.pw_two p).eqSymm)
    (Order.succ_le_succ up)

theorem width_bounds (hp : Γ ⊢[PRAAx] le two p)
    (hs : Γ ⊢[PRAAx] scales p D I C) (cut : Γ ⊢[PRAAx] le I D)
    (hc : Γ ⊢[PRAAx] le two c) :
    Γ ⊢[PRAAx] le one I ⋏ le I (pw p c) := by
  have pos := le_trans Common.one_le_two hp
  exact .andI (le_trans (Common.one_le_monus_of_lt one p hp) (width_lower pos hs))
    (le_trans cut (le_trans (le_of_lt (degree_upper pos hs cut)) (pw_le_pw_exp pos hc)))

#print axioms scale_sum
#print axioms two_le_scale
#print axioms width_lower
#print axioms scale_upper
#print axioms degree_upper
#print axioms width_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales
