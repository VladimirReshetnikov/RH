import IPRADerivations.Algebra.FiniteSeries.ScaledResidues
import IPRADerivations.Algebra.FiniteFields.Words.ScalarAction

/-! Evaluate the first two digits of a word on any pair of coefficients.
Scaling by t at modulus t p makes this evaluation linear over F_p. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteFields (sum_digit scalar_digit)
open WordField (valid plus mul pos)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p d H q t : PTm n}

def twoDigit (q F p A B x : PTm n) :=
  coeffAdd q F (coeffScale q F (coef p x zero) A) (coeffScale q F (coef p x one) B)
omit [Coefficients] in
ipra_subst twoDigit [subst_coeffAdd,subst_coeffScale,subst_coef]

theorem two_digit_fixed (F p A B x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (twoDigit q F p A B x) ≐ twoDigit q F p A B x := by
  unfold twoDigit
  ipra_rw [scalar_sum_vec _ _ _ _ _ hq,scale_mul _ _ _ _ _ hq,scale_mul _ _ _ _ _ hq,
    one_mul,one_mul] using [subst_coeffScale,subst_coeffAdd]

variable [ModularCoefficients]

theorem two_digit_low (F A B a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] twoDigit q F p A B a ≐ coeffScale q F a A := by
  unfold twoDigit
  ipra_rw [coef_const_zero hp ha,coef_const hp ha (le_refl one)] using [subst_coeffScale,subst_coeffAdd]
  refine (add_comm_vec _ _ _ _).eqTrans ?_
  exact (sum_congr _ _ (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _))
    (.eqRefl _)).eqTrans (zero_scalar _ _ _ _ hq)

theorem two_digit_basis (F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le two p) (hb : Γ ⊢[PRAAx] coeffScale q F one B ≐ B) :
    Γ ⊢[PRAAx] twoDigit q F p A B p ≐ B := by
  have pos := le_trans Common.one_le_two hp
  have mon := (one_mul p).eqSymm.eqTrans (congrMul (.eqRefl one) (pw_one_eq (Γ := Γ) p).eqSymm)
  have z := (coef_congr (.eqRefl _) mon (.eqRefl zero)).eqTrans
    (mono_coef_below pos (show Γ ⊢[PRAAx] lt zero one from le_refl _))
  have u := (coef_congr (.eqRefl _) mon (.eqRefl one)).eqTrans
    (mono_coef_at pos (show Γ ⊢[PRAAx] lt one p from hp))
  unfold twoDigit
  ipra_rw [z,u] using [subst_coeffScale,subst_coeffAdd]
  exact (sum_congr _ _ (ModularCoefficients.coeff_scale_dvd _ _ _ _ hq (rem_zero _))
    (.eqRefl _)).eqTrans ((zero_scalar _ _ _ _ hq).eqTrans hb)

theorem two_digit_sum (F A B x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] valid p d H) (hd : Γ ⊢[PRAAx] le two d) (split : Γ ⊢[PRAAx] q ≐ t*p) :
    let E := twoDigit q F p A B
    Γ ⊢[PRAAx] coeffScale q F t (E (plus p d x y)) ≐ coeffScale q F t (coeffAdd q F (E x) (E y)) := by
  dsimp only [twoDigit]
  ipra_rw [sum_digit h x y (show Γ ⊢[PRAAx] lt zero d from h.andE₂.andE₁),
    sum_digit h x y (show Γ ⊢[PRAAx] lt one d from hd)] using [subst_coeffScale,subst_coeffAdd]
  refine (scaled_sum_congr _ _ _ _ _ hq (scaled_residue F _ A hq (pos h) split)
    (scaled_residue F _ B hq (pos h) split)).eqTrans ?_
  exact scalar_right_congr _ _ _ ((sum_congr _ _ (scalar_add_vec _ _ _ _ _ hq)
    (scalar_add_vec _ _ _ _ _ hq)).eqTrans (coeff_add_interchange _ _ _ _ _ _ hq))

theorem two_digit_scalar (F A B a x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] valid p d H) (hd : Γ ⊢[PRAAx] le two d) (split : Γ ⊢[PRAAx] q ≐ t*p)
    (ha : Γ ⊢[PRAAx] lt a p) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    let E := twoDigit q F p A B
    Γ ⊢[PRAAx] coeffScale q F t (E (mul p d H a x)) ≐
      coeffScale q F t (coeffScale q F a (E x)) := by
  dsimp only [twoDigit]
  ipra_rw [scalar_digit h ha hx (show Γ ⊢[PRAAx] lt zero d from h.andE₂.andE₁),
    scalar_digit h ha hx (show Γ ⊢[PRAAx] lt one d from hd)] using [subst_coeffScale,subst_coeffAdd]
  refine (scaled_sum_congr _ _ _ _ _ hq (scaled_residue F _ A hq (pos h) split)
    (scaled_residue F _ B hq (pos h) split)).eqTrans ?_
  exact scalar_right_congr _ _ _ ((sum_congr _ _ (scale_mul _ _ _ _ _ hq).eqSymm
    (scale_mul _ _ _ _ _ hq).eqSymm).eqTrans (scalar_sum_vec _ _ _ _ _ hq).eqSymm)

#print axioms two_digit_fixed
#print axioms two_digit_low
#print axioms two_digit_basis
#print axioms two_digit_sum
#print axioms two_digit_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
