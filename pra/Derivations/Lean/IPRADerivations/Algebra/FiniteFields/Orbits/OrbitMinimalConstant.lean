import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitProductSplit
import IPRADerivations.Algebra.FiniteFields.Monic.MonicConstant
import IPRADerivations.Algebra.FiniteFields.ScalarOrder

/-! # Reading the full constant coefficient from the minimal polynomial

If a field element has minimal polynomial of degree e and the extension
has degree d, the constant coefficient of its full orbit polynomial
is the (d/e)-th power of the minimal constant coefficient modulo p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteFields (power_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H e w u : PTm n}

theorem OrbitRead.eval_zero (h : Γ ⊢[PRAAx] valid p d H) (w : PTm n) :
    Γ ⊢[PRAAx] OrbitRead.evaluateWord p d H zero w ≐ coef p w zero := by
  refine (OrbitRead.next_digit _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [right_zero h,monus_self] using [subst_plus,subst_coef]
  exact zero_plus h (lt_of_lt_of_le (coef_lt _ _ _ (pos h)) (le_base_pw h.andE₂.andE₁))

namespace Minimal

def powerConstant (p d e w : PTm n) := rem (pw (coef p w zero) (quo d e)) p

ipra_subst powerConstant [subst_coef,pw,rem,quo]

theorem short_constant (h : Γ ⊢[PRAAx] relation p d H u e w) :
    Γ ⊢[PRAAx] coef p w zero ≐ product p d H u zero e := by
  ipra_obtain ⟨f,hu,he,ed,_,_,_⟩ := h
  refine ((full_coef_below (D := w) (pos f) (i := zero) he).eqTrans
    (monic_coef (pos f) he)).eqSymm.eqTrans ?_
  refine (OrbitRead.eval_zero f _).eqSymm.eqTrans ?_
  ipra_rw [canonical h] using [subst_fullWord,OrbitRead.subst_evaluateWord]
  exact OrbitRead.eval_cycle f hu he (period h) ed (zero_lt_pw (pos f) _)

theorem full_constant (h : Γ ⊢[PRAAx] relation p d H u e w) :
    Γ ⊢[PRAAx] Monic.constant p d H u ≐ powerConstant p d e w := by
  have f := h.andE₁
  have hu := h.andE₂.andE₁
  have len := eq_of_dvd' (Common.pos_of_one_le h.andE₂.andE₂.andE₁) (divides h)
  have a := product_repeat f hu (zero_lt_pw (pos f) d) (period h) (quo d e)
  have b := power_residue f (coef p w zero) (quo d e)
  have c := (Division.div_mod_of_lt (Common.pos_of_one_le (pos f)) (coef_lt p w zero (pos f))).andE₂
  ipra_rw [len.eqSymm,← short_constant h] at a using [subst_product,subst_power]
  ipra_rw [c] at b using [subst_power]
  exact (Monic.constant_product f hu).eqTrans (a.eqTrans b)

#print axioms short_constant
#print axioms full_constant

end Minimal
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
