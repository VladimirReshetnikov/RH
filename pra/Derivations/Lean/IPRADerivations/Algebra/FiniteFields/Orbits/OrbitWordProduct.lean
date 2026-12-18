import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitWordEvaluation

/-! # Multiplicativity of polynomial evaluation over extension fields

Expand the first input by its successive digit truncations. Each new
summand is a scalar times a monomial. The degree bound ensures no
term of the product is lost when the coefficient word is read. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports
open Annihilator (trunc subst_trunc trunc_next digit_scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H x u v k L a : PTm n}

theorem eval_monomial (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] evaluateWord p d H x (xw p k) ≐ power p d H x k := by
  have span := le_trans (Order.succ_le_succ hk) (limit d)
  have e : Γ ⊢[PRAAx] scaled p d (xw p k) one ≐ xw p k :=
    (pmul_comm _ _ _ _ (pos h)).eqTrans
      (pmul_one_left _ _ _ (base h) (full_lt_width (base h) (zero_lt_pw (pos h) _) span))
  have t := eval_monomial_mul h hx (le_refl one) (lt_congr (.eqRefl _) (pw_one_eq p).eqSymm (base h))
    (le_congr (succ_eq_add_one _ ) (.eqRefl _) (Order.succ_le_succ hk))
  ipra_rw [e,eval_const h x (base h),left_one h (power_lt h _ _)] at t using
    [subst_evaluateWord,subst_mul]
  exact t

private theorem eval_term (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hL : Γ ⊢[PRAAx] le one L) (hu : Γ ⊢[PRAAx] lt u (pw p L))
    (ha : Γ ⊢[PRAAx] lt a p) (hk : Γ ⊢[PRAAx] le k d)
    (fit : Γ ⊢[PRAAx] le (k+L) (succ d)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d (scaled p d a (xw p k)) u) ≐
      mul p d H (evaluateWord p d H x u) (evaluateWord p d H x (scaled p d a (xw p k))) := by
  have step : Γ ⊢[PRAAx] scaled p d (scaled p d a (xw p k)) u ≐
      scaled p d a (scaled p d (xw p k) u) := pmul_assoc _ _ _ _ _ (pos h)
  ipra_rw [step,eval_scale h hx ha,eval_scale h hx ha,eval_monomial_mul h hx hL hu fit,
    eval_monomial h hx hk] using [subst_evaluateWord,subst_mul]
  have a' := lt_of_lt_of_le ha (le_base_pw h.andE₂.andE₁)
  have b := eval_lt h x u
  have c := power_lt h x k
  refine (assoc h a' b c).eqSymm.eqTrans (Prf.eqTrans ?_ (assoc h b a' c))
  ipra_rw [comm h a] using [subst_mul]

private theorem eval_sum (h : Γ ⊢[PRAAx] valid p d H) {b c : PTm n}
    (step : Γ ⊢[PRAAx] plus p d a b ≐ c)
    (ha : Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d a u) ≐
      mul p d H (evaluateWord p d H x u) (evaluateWord p d H x a))
    (hb : Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d b u) ≐
      mul p d H (evaluateWord p d H x u) (evaluateWord p d H x b)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d c u) ≐
      mul p d H (evaluateWord p d H x u) (evaluateWord p d H x c) := by
  have dist : Γ ⊢[PRAAx] scaled p d (plus p d a b) u ≐
      plus p d (scaled p d a u) (scaled p d b u) := pmul_add_left _ _ (pos h) _ _ _
  ipra_rw [step.eqSymm,dist,eval_add h,eval_add h,ha,hb,distribute h] using
    [subst_evaluateWord,subst_scaled,subst_plus,subst_mul]

theorem eval_trunc_mul (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hL : Γ ⊢[PRAAx] le one L) (hu : Γ ⊢[PRAAx] lt u (pw p L))
    (v : PTm n) (hk : Γ ⊢[PRAAx] le k d) (fit : Γ ⊢[PRAAx] le (k+L) (succ (succ d))) :
    Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d (trunc p v k) u) ≐
      mul p d H (evaluateWord p d H x u) (evaluateWord p d H x (trunc p v k)) := by
  ipra_induct_upto k using [subst_evaluateWord,subst_scaled,subst_mul,subst_trunc]
  · have e : Γ ⊢[PRAAx] scaled p d zero u ≐ zero := pmul_zero_left _ _ _ (pos h)
    unfold trunc
    ipra_rw [pw_zero,rem_one,e,eval_const h x (pos h),right_zero h] using
      [subst_evaluateWord,subst_scaled,subst_mul]
  · ipra_step [ih,hi] with [h,hx,hL,hu,hk,fit] using
      [subst_valid,subst_evaluateWord,subst_scaled,subst_mul,subst_trunc]
    ipra_scope i sh Δ shifting [p,d,u,v,x,L]
    have below := le_trans hi hk
    have fit' : Δ ⊢[PRAAx] le (i+L') (succ d') :=
      Order.le_of_lt_succ (le_congr (succ_add _ _) (.eqRefl _) (le_trans (add_le_add_right _ hi) fit))
    have co := coef_lt p' v' i (pos h)
    have digit : Δ ⊢[PRAAx] scaled p' d' (coef p' v' i) (xw p' i) ≐
        mul p' d' (sh H) (coef p' v' i) (xw p' i) :=
      (pmul_const (pos h) co).eqTrans (digit_scaled h v' below).eqSymm
    have step : Δ ⊢[PRAAx] plus p' d' (trunc p' v' i) (scaled p' d' (coef p' v' i) (xw p' i)) ≐
        trunc p' v' (succ i) := (congr_plus _ _ (.eqRefl _) digit).eqTrans (trunc_next h _ below)
    exact eval_sum h step ih (eval_term h hx hL hu co (le_of_lt below) fit')

theorem eval_mul (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hL : Γ ⊢[PRAAx] le one L) (hu : Γ ⊢[PRAAx] lt u (pw p L))
    (hv : Γ ⊢[PRAAx] lt v (pw p k)) (hk : Γ ⊢[PRAAx] le k d)
    (fit : Γ ⊢[PRAAx] le (k+L) (succ (succ d))) :
    Γ ⊢[PRAAx] evaluateWord p d H x (scaled p d v u) ≐
      mul p d H (evaluateWord p d H x v) (evaluateWord p d H x u) := by
  have z : Γ ⊢[PRAAx] trunc p v k ≐ v :=
    (Division.div_mod_of_lt (Common.pos_of_one_le (zero_lt_pw (pos h) k)) hv).andE₂
  have a := eval_trunc_mul h hx hL hu v hk fit
  ipra_rw [z,comm h] at a using [subst_evaluateWord,subst_scaled,subst_mul]
  exact a

#print axioms eval_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
