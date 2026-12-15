import IPRADerivations.Algebra.FiniteSeries.QuadraticRelation

/-! Evaluate a quadratic word at a square root of −c in a coefficient algebra.
The map preserves products and powers after scaling by the cofactor of p. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra exports
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (valid mul power base pos)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {p c q t F R S B : PTm n}

def quadraticEval (q F R S p B x : PTm n) :=
  twoDigit q F p (coeffUnit q F R S) B x
omit [Coefficients] in
ipra_subst quadraticEval [subst_twoDigit,subst_coeffUnit]

variable [ModularCoefficients]

theorem quadratic_eval_one (B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] quadraticEval q F R S p B one ≐ coeffUnit q F R S :=
  (two_digit_low _ _ _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp)
    (show Γ ⊢[PRAAx] lt one p from hp)).eqTrans (coeff_unit_one _ _ _ _ hq hF hR)

theorem quadratic_eval_mul {x y : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (split : Γ ⊢[PRAAx] q ≐ t*p)
    (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hb : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c))
    (hx : Γ ⊢[PRAAx] lt x (pw p two)) (hy : Γ ⊢[PRAAx] lt y (pw p two)) :
    let E := quadraticEval q F R S p B
    Γ ⊢[PRAAx] coeffScale q F t (E (mul p two (rem c p) x y)) ≐
      coeffScale q F t (coeffMul q F R S (E x) (E y)) := by
  have u := le_trans Common.one_le_two hq
  exact two_digit_product _ _ _ _ _ _ _ u hF split h hx hy (unit_square _ _ _ _ hq hF hR) hb
    (two_digit_square _ _ _ _ u split h sq)

theorem quadratic_eval_power {x : PTm n} (i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (split : Γ ⊢[PRAAx] q ≐ t*p)
    (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hb : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S B B ≐ coeffScale q F (pred q) (coeffScalar q F R S c))
    (hx : Γ ⊢[PRAAx] lt x (pw p two)) :
    let E := quadraticEval q F R S p B
    Γ ⊢[PRAAx] coeffScale q F t (E (power p two (rem c p) x i)) ≐
      coeffScale q F t (coeffPower q F R S (E x) i) := by
  dsimp only
  ipra_induct i using [subst_coeffScale,subst_coeffPower,subst_quadraticEval,WordField.subst_power,rem]
  · ipra_rw [WordField.initial,coeff_power_zero,quadratic_eval_one B hq hF hR (base h)]
      using [subst_coeffScale,subst_quadraticEval]
  · ipra_step [ih] with [hq,hF,hR,split,h,hb,sq,hx] using [subst_coeffScale,subst_coeffPower,
      subst_quadraticEval,WordField.subst_valid,WordField.subst_power,subst_coeffUnit,subst_coeffMul,
      subst_coeffScalar,rem,pw]
    ipra_rw [WordField.advance,coeff_power_succ] using [subst_coeffScale,subst_quadraticEval]
    refine (quadratic_eval_mul hq hF hR split h hb sq (WordField.power_lt h _ _) hx).eqTrans ?_
    exact scaled_product_congr _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF ih (.eqRefl _)

#print axioms quadratic_eval_one
#print axioms quadratic_eval_mul
#print axioms quadratic_eval_power

end LeanProofs.IPRA.Algebra.FiniteSeries
