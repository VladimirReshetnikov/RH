import IPRADerivations.Algebra.FiniteFields.FormalDerivative
import IPRADerivations.Algebra.FiniteFields.RootDegreeBridge

/-! # Separability of a word field's defining polynomial

When the degree is at least two, the class of X is a unit. Its Fermat
exponent gives a multiple X^g − 1 of the defining polynomial with p ∤ g.
Differentiating that product rules out a zero derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open WordField (width size valid member)
open WordField.Annihilator (point room monic_ne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H N A : PTm n}

/-- Once the width covers the degree, increasing it preserves the derivative word. -/
theorem pderiv_shrink (hp : Γ ⊢[PRAAx] le one p)
    (hA : Γ ⊢[PRAAx] lt A (pw p (succ d))) (hd : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] pderiv p N A ≐ pderiv p d A := by
  refine word_ext hp (pderiv_low hp hA hd) (pderiv_lt _ _ _ hp) ?_
  simp only [shf_pderiv]
  ipra_step [hi] with [hp,hd]
  exact (pderiv_coef_succ _ _ _ hp (lt_of_lt_of_le hi hd)).eqTrans
    (pderiv_coef_succ _ _ _ hp hi).eqSymm

/-- A zero derivative forces the characteristic to divide every positive
period of the class of X. -/
theorem dvd_exponent_of_pderiv_zero {g : PTm n}
    (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] le one g)
    (period : Γ ⊢[PRAAx] WordField.power p d H (point p d H) g ≐ one)
    (zeroDeriv : Γ ⊢[PRAAx] pderiv p d (fullWord p d H) ≐ zero) :
    Γ ⊢[PRAAx] dvd p g := by
  let M := d + g
  let N := width M
  have hp := WordField.base h
  have pos := WordField.pos h
  have hf := h.andE₂.andE₂.andE₁
  have hdM : Γ ⊢[PRAAx] le d M := le_add_right d g
  have hgM : Γ ⊢[PRAAx] le g M := le_add_left g d
  have hdN := le_trans hdM (WordField.fits M)
  have hgN : Γ ⊢[PRAAx] lt g N := lt_of_le_of_lt hgM (room M)
  have z := rmod_of_power h hg hdM hgM period
  have divides := WordField.RootDegree.divides_of_rmod hp hf hg hdM hgM z
  have factor := word_of_divides_at_width hp hf (pred_lt_pw hp hg)
    (Common.lt_succ_of_le (le_of_lt hgN)) divides
  have roomQ : Γ ⊢[PRAAx] le (succ g) (monus N d) := by
    have r : Γ ⊢[PRAAx] le (d + succ g) N :=
      le_congr (add_succ d g).eqSymm (.eqRefl _) (room M)
    exact le_congr (.eqRefl _)
      (Common.monus_of_eq ((eq_add_of_le r).eqTrans (add_assoc _ _ _))).eqSymm (le_add_right _ _)
  have hQ := lt_of_lt_of_le (full_lt hp factor.andE₂.andE₁)
    (pw_le_pw_exp pos (le_trans (Order.succ_le_succ (Common.monus_le_self g d)) roomQ))
  have zeroAt := (pderiv_shrink pos (full_lt hp hf) hdN).eqTrans zeroDeriv
  refine dvd_exponent_of_pderiv_product_zero h hg hdM hgM hQ factor.andE₂.andE₂ ?_
  refine (rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) zeroAt (.eqRefl _))).eqTrans ?_
  exact (rmod_congr_arg (pmul_zero_left _ _ _ pos)).eqTrans (rmod_low hp hf hdN (zero_lt_pw pos d))

/-- The derivative of a valid defining word of degree at least two is a
nonzero field element. No separate assumption on the low word is needed. -/
theorem pderiv_member (h : Γ ⊢[PRAAx] valid p d H) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] member p d (pderiv p d (fullWord p d H)) := by
  have hp := WordField.base h
  have pos := WordField.pos h
  have hx : Γ ⊢[PRAAx] point p d H ≐ xw p one :=
    rmod_low hp h.andE₂.andE₂.andE₁ (WordField.fits d)
      (full_lt_width hp (zero_lt_pw pos one) hd)
  have unit : Γ ⊢[PRAAx] member p d (point p d H) :=
    .andI (WordField.Annihilator.point_lt h)
      (.impI ((monic_ne pos one zero).wk.impE (hx.eqSymm.wk.eqTrans .hyp0)))
  have hg : Γ ⊢[PRAAx] le one (size p d) :=
    Common.one_le_monus_of_lt _ _ (WordField.identity h).andE₁
  have period := WordField.fermat h unit
  refine .andI (pderiv_lt _ _ _ pos) ?_
  ipra_enter [bad] with [h,hg,period,hp]
  exact not_dvd_pred_pw hp h.andE₂.andE₁ (dvd_exponent_of_pderiv_zero h hg period bad)

#print axioms pderiv_shrink
#print axioms dvd_exponent_of_pderiv_zero
#print axioms pderiv_member

end LeanProofs.IPRA.Algebra.FiniteFields
