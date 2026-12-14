import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.BinderTactics

/-! # Halving modulo an odd integer -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The integer (q + 1)/2 for odd q. -/
def halfUnit (q : PTm n) := succ (quo q two)

ipra_subst halfUnit [quo, two]

theorem twice_half_unit (q : PTm n) (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] two * halfUnit q ≐ q + one := by
  have h := (div_mod_at (x := q) (Common.two_pos (Γ := Γ))).andE₁.eqTrans (congrAdd (.eqRefl _) odd)
  unfold halfUnit
  ipra_lc -natEq h

theorem half_unit_lt (q : PTm n) (hq : Γ ⊢[PRAAx] le two q) (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] lt (halfUnit q) q := by
  have h := Division.le_quo_of_mul_le Common.two_pos (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hq)
  have e := twice_half_unit q odd
  unfold halfUnit at e ⊢
  ipra_le sl h with natEq e

/-- The statement includes modulus one, so it applies to all powers of an odd number. -/
theorem twice_half_mul (q x : PTm n) (hq : Γ ⊢[PRAAx] le one q) (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] rem (two * halfUnit q * x) q ≐ rem x q := by
  have e : Γ ⊢[PRAAx] two * halfUnit q * x ≐ x + q * x := by
    ipra_lc 𝔞 x * natEq (twice_half_unit q odd)
  exact (congrAp2 remF e (.eqRefl _)).eqTrans (Division.div_mod_add_mul (Common.pos_of_one_le hq)).andE₂

theorem twice_half_mod (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] rem (two * halfUnit q) q ≐ rem one q :=
  (congrAp2 remF (Common.mul_one_right _).eqSymm (.eqRefl _)).eqTrans (twice_half_mul q one hq odd)

theorem odd_power (p k : PTm n) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    Γ ⊢[PRAAx] rem (pw p k) two ≐ one := by
  have one_rem : Γ ⊢[PRAAx] rem (one : PTm n) two ≐ one :=
    (Division.div_mod_of_lt Common.two_pos (le_refl two)).andE₂
  exact (Foundations.ChineseRemainder.rem_pow_congr Common.two_pos (odd.eqTrans one_rem.eqSymm) k).eqTrans
    ((congrAp2 remF (Order.pw_one_base k) (.eqRefl _)).eqTrans one_rem)

#print axioms subst_halfUnit
#print axioms twice_half_unit
#print axioms half_unit_lt
#print axioms twice_half_mul
#print axioms twice_half_mod
#print axioms odd_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
