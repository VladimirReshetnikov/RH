import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitPowers
import IPRADerivations.Algebra.FiniteFields.Annihilators.AnnihilatorDigits

/-! # Evaluating polynomial words through degree d in the degree-d field

Read one digit more than the field width, so that the leading term of
a monic relation of degree d is included. Multiplication by a monomial
shifts this reading whenever the product still fits. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H x u v k L : PTm n}

def evaluateWord (p d H x u : PTm n) := scan p d H x u (succ d) (succ d)
ipra_subst evaluateWord [subst_scan]

theorem eval_lt (h : Γ ⊢[PRAAx] valid p d H) (x u : PTm n) :
    Γ ⊢[PRAAx] lt (evaluateWord p d H x u) (pw p d) :=
  scan_lt h _ _ _ _

theorem eval_const (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) (hu : Γ ⊢[PRAAx] lt u p) :
    Γ ⊢[PRAAx] evaluateWord p d H x u ≐ u :=
  constant h x hu d

theorem eval_add (h : Γ ⊢[PRAAx] valid p d H) (x u v : PTm n) :
    Γ ⊢[PRAAx] evaluateWord p d H x (plus p d u v) ≐
      plus p d (evaluateWord p d H x u) (evaluateWord p d H x v) :=
  add h x u v (limit d) (le_refl _)

theorem eval_scale (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hu : Γ ⊢[PRAAx] lt u p) (v : PTm n) :
    Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d u v) ≐ mul p d H u (evaluateWord p d H x v) :=
  scale h hx hu v (limit d) (le_refl _)

theorem eval_shift (h : Γ ⊢[PRAAx] valid p d H) (x : PTm n) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (raise p d u) ≐ mul p d H (evaluateWord p d H x u) x := by
  refine (shift h x u).eqTrans ?_
  unfold read evaluateWord
  ipra_rw [pad h x hu] using [subst_mul]

theorem eval_monomial_mul (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hL : Γ ⊢[PRAAx] le one L) (hu : Γ ⊢[PRAAx] lt u (pw p L))
    (fit : Γ ⊢[PRAAx] le (k+L) (succ d)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d (xw p k) u) ≐
      mul p d H (evaluateWord p d H x u) (power p d H x k) := by
  ipra_induct_upto k using [subst_evaluateWord,subst_scaled,subst_power,subst_mul,subst_xw]
  · have sm := le_trans (le_add_left L k) (le_trans fit (limit d))
    have e : Γ ⊢[PRAAx] scaled p d (xw p zero) u ≐ u :=
      (four_congr mulProg (.eqRefl _) (.eqRefl _) (xw_zero_eq p) (.eqRefl _)).eqTrans
        (pmul_one_left _ _ _ (base h) (lt_of_lt_of_le hu (pw_le_pw_exp (pos h) sm)))
    ipra_rw [e,initial,right_one h (eval_lt h x u)] using [subst_evaluateWord,subst_mul]
  · ipra_step [ih,hi] with [h,hx,hL,hu,fit] using
      [subst_valid,subst_evaluateWord,subst_scaled,subst_power,subst_mul,subst_xw]
    ipra_scope i sh Δ shifting [d,p,u,x,L]
    have fit' := le_trans (add_le_add_right _ hi) fit
    have lt' : Δ ⊢[PRAAx] lt i d' := le_of_add_le_add_right
      (le_congr (.eqRefl _) (succ_eq_add_one _) (le_trans (add_le_add_left _ hL) fit'))
    have small := pmul_low_of_le_succ (pos h) (full_lt (base h) (zero_lt_pw (pos h) i)) hu
      fit' (fits d')
    have step : Δ ⊢[PRAAx] scaled p' d' (xw p' (succ i)) u' ≐
        raise p' d' (scaled p' d' (xw p' i) u') := by
      exact (four_congr mulProg (.eqRefl _) (.eqRefl _)
        (xw_succ (base h) (le_trans (Order.succ_le_succ lt') (limit d'))).eqSymm (.eqRefl _)).eqTrans
        (pmul_assoc _ _ _ _ _ (pos h))
    ipra_rw [step,eval_shift h x' small,ih,advance] using [subst_evaluateWord,subst_mul]
    exact assoc h (eval_lt h x' u') (power_lt h _ _) hx

#print axioms eval_monomial_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
