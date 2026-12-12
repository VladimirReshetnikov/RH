import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Generator
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.FirstLayerRead
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.MonoConv

/-! The constant words form the field presented by X.
Transfer its Fermat identity to every larger degree. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x y : PTm n}

theorem linear (h : Γ ⊢[PRAAx] valid p d H) : Γ ⊢[PRAAx] valid p one zero :=
  .andI h.andE₁ (.andI (le_refl _) (.andI (zero_lt_pw (pos h) one) (irred_one _ _)))

theorem scalar_product (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x p)
    (hy : Γ ⊢[PRAAx] lt y p) : Γ ⊢[PRAAx] mul p d H x y ≐ rem (x*y) p := by
  have r := (div_mod_at (Γ := Γ) (x := x*y) (Common.pos_of_one_le (pos h))).andE₂
  have b := lt_of_lt_of_le r (le_base_pw h.andE₂.andE₁)
  have e := (pmul_const (N := width d) (Y := y) (pos h) hx).eqTrans
    (psmul_low_word (pos h) hy (le_trans h.andE₂.andE₁ (fits d)))
  exact (rmod_congr_arg e).eqTrans (rmod_low (base h) h.andE₂.andE₂.andE₁ (fits d) b)

theorem scalar_power (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x p) (i : PTm n) :
    Γ ⊢[PRAAx] power p d H x i ≐ power p one zero x i := by
  ipra_induct i using [subst_power]
  · exact (initial _ _ _ _).eqTrans (initial _ _ _ _).eqSymm
  · ipra_step [ih] with [h,hx] using [subst_power,subst_valid]
    have a := lt_congr (.eqRefl _) (pw_one_eq _) (power_lt (linear h) (Syn.shift x) (var 0))
    ipra_rw [advance,advance,ih,scalar_product h a hx,scalar_product (linear h) a hx] using [subst_mul]

theorem scalar_fixed (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x p) :
    Γ ⊢[PRAAx] power p d H x p ≐ x := by
  have e := fixed (linear h) (lt_congr (.eqRefl _) (pw_one_eq p).eqSymm hx)
  ipra_rw [pw_one_eq] at e using [subst_power]
  exact (scalar_power h hx p).eqTrans e

#print axioms linear
#print axioms scalar_product
#print axioms scalar_power
#print axioms scalar_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
