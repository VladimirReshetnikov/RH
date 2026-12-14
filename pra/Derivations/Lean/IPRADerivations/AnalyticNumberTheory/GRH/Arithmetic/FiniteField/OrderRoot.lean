import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Generator

/-! # Roots of prescribed order in the polynomial field

Raising a generator to the cofactor of a positive divisor of the group
order produces an element of exactly that order. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderRoot (p d H m : PTm n) :=
  power p d H (maximal p d H) (quo (size p d) m)

ipra_subst orderRoot [subst_power,subst_maximal,quo,subst_ap2,subst_size]

theorem order_root {p d H m : PTm n} (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd m (size p d)) :
    Γ ⊢[PRAAx] member p d (orderRoot p d H m) ⋏ order p d H (orderRoot p d H m) ≐ m := by
  have g := cyclic h
  have split := (eq_of_dvd' (Common.pos_of_one_le hm) hd).eqTrans (mul_comm _ _)
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) split (size_pos h))
  exact .andI (power_mem h g.andE₁ _) (order_factor h g.andE₁ pos hm (g.andE₂.eqTrans split))

/-- Minimality alone excludes every smaller positive exponent. -/
theorem proper_power {p d H a m k : PTm n} (ha : Γ ⊢[PRAAx] order p d H a ≐ m)
    (small : Γ ⊢[PRAAx] lt k m) (ne : Γ ⊢[PRAAx] neg (k ≐ zero)) :
    Γ ⊢[PRAAx] neg (power p d H a k ≐ one) := by
  refine .impI (lt_irrefl k _ (lt_of_lt_of_le small.wk ?_))
  exact le_congr ha.wk (.eqRefl _) (minimal _ _ _ _ _ (OrderTactics.one_le_of_ne_zero ne.wk) Prf.hyp0)

#print axioms order_root
#print axioms proper_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
