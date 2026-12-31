import IPRADerivations.Algebra.QuadraticPullbackMod
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.SignedModulusRestriction

/-! # Restricting quadratic congruences to a divisor

A positive modulus gives positive divisors. Reducing each signed
coordinate a second time therefore preserves both equalities,
including when the common scale shares factors with the divisor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.QBody

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem congr_restrict (u v : QT n) (K d : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K) (h : Γ ⊢[PRAAx] congr u v K) :
    Γ ⊢[PRAAx] congr u v d := by
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl one) (factor_of_dvd hd) hk)
  exact .andI (ZB.residue_of_dvd hk pos hd h.andE₁) (ZB.residue_of_dvd hk pos hd h.andE₂)

theorem scaled_congr_restrict (G H : QBody) (e : ZT n) (K d N g h : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K)
    (r : Γ ⊢[PRAAx] scaledCongr G H e K N g h) :
    Γ ⊢[PRAAx] scaledCongr G H e d N g h := by
  refine .allImpI (.allImpI (congr_restrict _ _ _ _ ?_ ?_ r.allImpOpen.allImpOpen))
  · exact (Order.shift_one_le (Order.shift_one_le hk).wk).wk
  · exact (Gcd.shift_dvd (Gcd.shift_dvd hd).wk).wk

#print axioms congr_restrict
#print axioms scaled_congr_restrict

end LeanProofs.IPRA.QBody
