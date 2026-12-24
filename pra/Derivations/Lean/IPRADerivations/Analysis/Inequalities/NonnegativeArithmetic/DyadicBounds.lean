import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! # Dyadic bounds for natural powers and products -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.DyadicBounds

open_ipra
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] unit a ≐ unit b :=
  congrAp2 powF h (.eqRefl _)

theorem unit_add (a b : PTm n) : Γ ⊢[PRAAx] unit (a+b) ≐ unit a*unit b := pw_add two a b

theorem unit_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (unit a) (unit b) :=
  pw_le_pw_exp Common.one_le_two h

theorem unit_le_mul (a : PTm n) {v : PTm n} (hv : Γ ⊢[PRAAx] le one v) : Γ ⊢[PRAAx] le (unit a) (unit a*v) :=
  le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (unit a) hv)

theorem unit_five : Γ ⊢[PRAAx] unit (num 5 : PTm n) ≐ num 32 := pw_numeral 2 5

/-- `3^a ≤ 2^(2a)`. -/
theorem three_pow_le (a : PTm n) : Γ ⊢[PRAAx] le (pw (num 3) a) (unit (two*a)) :=
  le_congr (.eqRefl _) (pw_pow two two a)
    (pw_le_pw a (le_congr (.eqRefl _) (Common.pw_two two).eqSymm (by ipra_le!)))

/-- `a ≤ 2^a`. -/
theorem le_unit_self (a : PTm n) : Γ ⊢[PRAAx] le a (unit a) :=
  Foundations.DyadicGain.amplitude_absorb a

/-- `3^a · a ≤ 2^(3a)`. -/
theorem three_pow_mul_le (a : PTm n) : Γ ⊢[PRAAx] le (pw (num 3) a*a) (unit (num 3*a)) :=
  le_congr (.eqRefl _) ((unit_add (two*a) a).eqSymm.eqTrans (unit_congr (by ipra_ring)))
    (Common.mul_le_mul (three_pow_le a) (le_unit_self a))

/-- `7u ≤ 2^(u+3)`. -/
theorem seven_le (u : PTm n) : Γ ⊢[PRAAx] le (num 7*u) (unit (u+num 3)) :=
  le_congr (.eqRefl _) ((unit_add u (num 3)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 3))).eqSymm
    (by ipra_le! with [le_unit_self (Γ := Γ) u] : Γ ⊢[PRAAx] le (num 7*u) (unit u*num 8))

/-- `3^V · 7u · 2^(S+4) ≤ 2^(2V + (u+3) + (S+4))`. -/
theorem base_le (V u S : PTm n) :
    Γ ⊢[PRAAx] le (pw (num 3) V*(num 7*u)*unit (succ (succ (succ (succ S)))))
      (unit (two*V+(u+num 3)+succ (succ (succ (succ S))))) :=
  le_congr (.eqRefl _) ((unit_add _ _).eqTrans (congrMul (unit_add _ _) (.eqRefl _))).eqSymm
    (Common.mul_le_mul (Common.mul_le_mul (three_pow_le V) (seven_le u)) (le_refl _))

/-- `d·q ≤ m` implies `d·q ≤ 2^{m+3}`. -/
theorem precision_covers {d q m : PTm n} (h : Γ ⊢[PRAAx] le (d*q) m) :
    Γ ⊢[PRAAx] le (d*q) (unit (succ m+two)) := by
  ipra_le! with [h, le_unit_self (Γ := Γ) (succ m+two)]

/-- Up to exponent `b²`, both `b` and `2^e` are bounded by any
positive multiple of `(b²)^(b²)`. -/
theorem square_power (b e c : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (he : Γ ⊢[PRAAx] le e (b*b)) (hc : Γ ⊢[PRAAx] le one c) :
    let H := pw b two
    Γ ⊢[PRAAx] le b (c*pw H H) ⋏ le (pw two e) (c*pw H H) := by
  intro H
  have lower : Γ ⊢[PRAAx] le b H := le_base_pw Common.one_le_two
  have hH := le_trans hb lower
  have size := le_congr (.eqRefl _) (Common.pw_two b).eqSymm he
  have late : Γ ⊢[PRAAx] le (pw H H) (c*pw H H) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hc)
  exact .andI (le_trans lower (le_trans (le_base_pw (le_trans Common.one_le_two hH)) late))
    (le_trans (pw_le_pw_exp Common.one_le_two size) (le_trans (pw_le_pw H hH) late))

#print axioms square_power
#print axioms base_le
#print axioms precision_covers

end LeanProofs.IPRA.Analysis.DyadicBounds
