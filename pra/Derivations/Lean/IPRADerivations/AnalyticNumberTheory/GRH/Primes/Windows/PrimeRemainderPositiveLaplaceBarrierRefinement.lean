import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceBarrier
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! Rational power barrier observations decrease under denominator refinement.
Their two exact readings stay within one unit at the coarse denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open PrimeRemainderPositiveLaplaceBarrier (barrier barrier_bounds subst_barrier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem barrier_congr {a b j w D a' b' j' w' D' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') (hj : Γ ⊢[PRAAx] j ≐ j')
    (hw : Γ ⊢[PRAAx] w ≐ w') (hD : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] barrier a b j w D ≐ barrier a' b' j' w' D' := by
  ipra_congr (barrier (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [ha, hb, hj, hw, hD]

private theorem earlier_below (a b j w D x : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (hx : Γ ⊢[PRAAx] lt x (barrier a b j w D)) :
    Γ ⊢[PRAAx] lt (pw a j*pw x w) (pw b j*pw (two*D) w) := by
  have h := (barrier_bounds a b j w D ha).andE₂.andE₂.allE x
  have e : Γ ⊢[PRAAx] lt x (barrier a b j w D) ⟶ lt (pw a j*pw x w) (pw b j*pw (two*D) w) := by
    simpa only [Fm.subst_imp,subst_lt,PTm.subst_mul,pw,subst_ap2,subst_barrier,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift,two,one,PTm.subst_succ,PTm.subst_zero] using h
  exact e.impE hx

private theorem of_accepted (a b j w D x : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (hx : Γ ⊢[PRAAx] le (pw b j*pw (two*D) w) (pw a j*pw x w)) :
    Γ ⊢[PRAAx] le (barrier a b j w D) x := by
  refine .orE (lt_or_le x _) ?_ Prf.hyp0
  exact le_lt_absurd _ hx.wk (earlier_below a b j w D x ha.wk Prf.hyp0)

private theorem of_rejected (a b j w D x : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (hx : Γ ⊢[PRAAx] lt (pw a j*pw x w) (pw b j*pw (two*D) w)) :
    Γ ⊢[PRAAx] lt x (barrier a b j w D) := by
  refine .orE (lt_or_le x _) Prf.hyp0 ?_
  let r := barrier a b j w D
  have h : (le r x :: Γ) ⊢[PRAAx] le r x := Prf.hyp0
  have bigger := mul_le_mul_left (pw a j) (pw_le_pw w h)
  have accepts := (barrier_bounds (Γ := le r x :: Γ) a b j w D ha.wk).andE₂.andE₁
  exact le_lt_absurd _ (le_trans accepts bigger) hx.wk

private theorem scaled_power (a j w t H : PTm n) :
    Γ ⊢[PRAAx] (pw a j*pw t w)*pw H w ≐ pw a j*pw (t*H) w :=
  (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_mul_bases t H w).eqSymm)

private theorem scaled_target (b j w D H : PTm n) :
    Γ ⊢[PRAAx] (pw b j*pw (two*D) w)*pw H w ≐ pw b j*pw (two*(D*H)) w :=
  (scaled_power b j w (two*D) H).eqTrans (congrMul (.eqRefl _)
    (congrAp2 powF (.eqRefl _) (mul_assoc _ _ _)))

/-- Exact inequalities after clearing both denominators. If the old
denominator is positive, these give a drop of at most one old unit. -/
theorem refinement_bracket (a b j w D H : PTm n) (ha : Γ ⊢[PRAAx] le b a) (hH : Γ ⊢[PRAAx] le one H) :
    let r := barrier a b j w D
    let s := barrier a b j w (D*H)
    Γ ⊢[PRAAx] le s (r*H) ⋏ le (r*H) (s+H) := by
  intro r s
  have accepted := (barrier_bounds a b j w D ha).andE₂.andE₁
  have scaled := le_congr (scaled_target b j w D H) (scaled_power a j w r H)
    (mul_le_mul_right (pw H w) accepted)
  refine .andI (of_accepted a b j w (D*H) (r*H) ha scaled) ?_
  refine .orE (zero_or_succ r) ?_ ?_
  · exact le_congr ((congrMul Prf.hyp0 (.eqRefl H)).eqTrans (zero_mul H)).eqSymm (.eqRefl _) (zero_le _)
  · have prev : ((r ≐ succ (pred r)) :: Γ) ⊢[PRAAx] lt (pred r) r :=
      le_congr (.eqRefl _) (Prf.hyp0 : ((r ≐ succ (pred r)) :: Γ) ⊢[PRAAx] r ≐ succ (pred r)).eqSymm
        (le_refl (succ (pred r)))
    have rejected := earlier_below a b j w D (pred r) ha.wk prev
    have scaledRejected := lt_congr (scaled_power a j w (pred r) H) (scaled_target b j w D H)
      (Order.mul_lt_mul_right (pw_one_le hH.wk w) rejected)
    have lower := of_rejected a b j w (D*H) (pred r*H) ha.wk scaledRejected
    have read : ((r ≐ succ (pred r)) :: Γ) ⊢[PRAAx] r*H ≐ pred r*H+H :=
      (congrMul Prf.hyp0 (.eqRefl H)).eqTrans (succ_mul _ _)
    exact le_congr read.eqSymm (.eqRefl _) (add_le_add_right H (le_of_lt lower))

/-- Independent later dyadic clocks yield the same refinement bound. -/
theorem dyadic_refinement_bracket (a b j w p q : PTm n) (ha : Γ ⊢[PRAAx] le b a) (hpq : Γ ⊢[PRAAx] le p q) :
    let H := unit (monus q p)
    let r := barrier a b j w (unit p)
    let s := barrier a b j w (unit q)
    Γ ⊢[PRAAx] le s (r*H) ⋏ le (r*H) (s+H) := by
  intro H r s
  have stage : Γ ⊢[PRAAx] unit q ≐ unit p*H :=
    (congrAp2 powF (eq_add_of_le hpq) (.eqRefl _)).eqTrans (pw_add two p (monus q p))
  have read := barrier_congr (.eqRefl a) (.eqRefl b) (.eqRefl j) (.eqRefl w) stage
  have h := refinement_bracket a b j w (unit p) H ha (unit_positive (monus q p))
  exact .andI (le_congr read.eqSymm (.eqRefl _) h.andE₁)
    (le_congr (.eqRefl _) (congrAdd read.eqSymm (.eqRefl _)) h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceBarrierRefinement
