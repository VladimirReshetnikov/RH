import IPRADerivations.Algebra.FiniteSeries.TwoDigitEvaluation
import IPRADerivations.Algebra.FiniteFields.QuadraticGenerator

/-! A linear map out of a quadratic field respects a given multiplier
if it does so on 1 and X. Comparisons are made after scaling by t. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra exports
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteFields.Quadratic (quadratic_product_expansion)
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c q t : PTm n}

variable [Coefficients] [ModularCoefficients]

theorem two_digit_action (F R S A B x y Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (split : Γ ⊢[PRAAx] q ≐ t*p)
    (h : Γ ⊢[PRAAx] valid p two c) (hx : Γ ⊢[PRAAx] lt x (pw p two))
    (hy : Γ ⊢[PRAAx] lt y (pw p two))
    (u : Γ ⊢[PRAAx] coeffScale q F t (twoDigit q F p A B y) ≐
      coeffScale q F t (coeffMul q F R S A Y))
    (v : Γ ⊢[PRAAx] coeffScale q F t (twoDigit q F p A B (mul p two c p y)) ≐
      coeffScale q F t (coeffMul q F R S B Y)) :
    let E := twoDigit q F p A B
    Γ ⊢[PRAAx] coeffScale q F t (E (mul p two c x y)) ≐
      coeffScale q F t (coeffMul q F R S (E x) Y) := by
  dsimp only
  ipra_rw [quadratic_product_expansion x y h hx hy] using [subst_coeffScale,subst_twoDigit]
  refine (two_digit_sum _ _ _ _ _ hq h (le_refl _) split).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _ (add_mul_vec _ _ _ _ _ _ _ hq)).eqSymm
  refine scaled_sum_congr _ _ _ _ _ hq ?_ ?_
  · refine (two_digit_scalar _ _ _ _ _ hq h (le_refl _) split (coef_lt _ _ _ (pos h)) hy).eqTrans ?_
    exact (scaled_action_congr _ _ _ _ hq u).eqTrans
      (scalar_right_congr _ _ _ (coeff_scalar_left _ _ _ _ _ _ _ hq).eqSymm)
  · refine (two_digit_scalar _ _ _ _ _ hq h (le_refl _) split (coef_lt _ _ _ (pos h)) (bound h p y)).eqTrans ?_
    exact (scaled_action_congr _ _ _ _ hq v).eqTrans
      (scalar_right_congr _ _ _ (coeff_scalar_left _ _ _ _ _ _ _ hq).eqSymm)

omit [ModularCoefficients] in
/-- An idempotent A acting as the identity on B fixes the entire image. -/
theorem two_digit_unit (F R S p A B x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (ha : Γ ⊢[PRAAx] coeffMul q F R S A A ≐ A)
    (hb : Γ ⊢[PRAAx] coeffMul q F R S A B ≐ B) :
    Γ ⊢[PRAAx] coeffMul q F R S A (twoDigit q F p A B x) ≐ twoDigit q F p A B x := by
  unfold twoDigit
  refine (mul_add_vec _ _ _ _ _ _ _ hq).eqTrans ?_
  exact sum_congr _ _
    ((coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans (scalar_right_congr _ _ _ ha))
    ((coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqTrans (scalar_right_congr _ _ _ hb))

/-- One square comparison suffices to transport all products. -/
theorem two_digit_product (F R S A B x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (split : Γ ⊢[PRAAx] q ≐ t*p) (h : Γ ⊢[PRAAx] valid p two c)
    (hx : Γ ⊢[PRAAx] lt x (pw p two)) (hy : Γ ⊢[PRAAx] lt y (pw p two))
    (ha : Γ ⊢[PRAAx] coeffMul q F R S A A ≐ A)
    (hb : Γ ⊢[PRAAx] coeffMul q F R S A B ≐ B)
    (sq : Γ ⊢[PRAAx] coeffScale q F t (twoDigit q F p A B (mul p two c p p)) ≐
      coeffScale q F t (coeffMul q F R S B B)) :
    let E := twoDigit q F p A B
    Γ ⊢[PRAAx] coeffScale q F t (E (mul p two c x y)) ≐
      coeffScale q F t (coeffMul q F R S (E x) (E y)) := by
  have pB := lt_congr (FiniteFields.Quadratic.basis_word p) (.eqRefl _)
    (full_lt (base h) (zero_lt_pw (pos h) one))
  have fixed := (scalar_right_congr _ _ one hb.eqSymm).eqTrans ((one_product _ _ _ _ _ _ hq).eqTrans hb)
  have basis := (two_digit_basis F A B hq (base h) fixed).eqTrans hb.eqSymm
  have hit := two_digit_action F R S A B y p B hq split h hy pB
    (scalar_right_congr _ _ t basis) sq
  refine two_digit_action _ _ _ _ _ _ _ _ hq split h hx hy
    (scalar_right_congr _ _ _ (two_digit_unit _ _ _ _ _ _ _ hq hF ha hb).eqSymm) ?_
  ipra_rw [comm h p y,coeff_mul_comm _ _ _ _ B _ hq hF]
    using [subst_coeffScale,subst_coeffMul,subst_twoDigit]
  exact hit

#print axioms two_digit_action
#print axioms two_digit_unit
#print axioms two_digit_product

end LeanProofs.IPRA.Algebra.FiniteSeries
