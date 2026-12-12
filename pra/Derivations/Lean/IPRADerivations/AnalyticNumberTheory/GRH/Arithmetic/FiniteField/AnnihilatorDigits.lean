import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Constants

/-! Recover a field word from its successive truncations.
At step k add the k-th base-p digit times the monomial X^k.
All truncations here lie below the defining degree. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p e W k i : PTm n}

def trunc (p x k : PTm n) := rem x (pw p k)
ipra_subst trunc

theorem trunc_lt (h : Γ ⊢[PRAAx] valid p e W) (x : PTm n) (hk : Γ ⊢[PRAAx] le k e) :
    Γ ⊢[PRAAx] lt (trunc p x k) (pw p e) :=
  lt_of_lt_of_le (rem_pw_lt (pos h)) (pw_le_pw_exp (pos h) hk)

theorem digit_scaled (h : Γ ⊢[PRAAx] valid p e W) (x : PTm n) (hk : Γ ⊢[PRAAx] lt k e) :
    Γ ⊢[PRAAx] mul p e W (coef p x k) (xw p k) ≐
      psmul p (width e) (coef p x k) (xw p k) := by
  have hp := pos h
  have u := full_lt_width (base h) (zero_lt_pw hp k) hk
  have a := pmul_const (N := width e) (Y := xw p k) hp (coef_lt p x k hp)
  have b := rmod_low (base h) h.andE₂.andE₂.andE₁ (fits e)
    (psmul_low (c := coef p x k) hp u (fits e))
  exact (rmod_congr_arg a).eqTrans b

theorem digit_action (h : Γ ⊢[PRAAx] valid p e W) (x : PTm n)
    (hk : Γ ⊢[PRAAx] lt k e) (hi : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] coef p (mul p e W (coef p x k) (xw p k)) i ≐
      rem (coef p x k * coef p (xw p k) i) p := by
  exact (coef_congr (.eqRefl _) (digit_scaled h x hk) (.eqRefl _)).eqTrans
    (psmul_coef _ _ _ _ (pos h) (lt_of_lt_of_le hi (fits e)))

theorem trunc_digit (h : Γ ⊢[PRAAx] valid p e W) (x : PTm n)
    (hk : Γ ⊢[PRAAx] lt k e) (hi : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] coef p (plus p e (trunc p x k) (mul p e W (coef p x k) (xw p k))) i ≐
      coef p (trunc p x (succ k)) i := by
  have hp := pos h
  have iE := lt_of_lt_of_le hi hk
  refine (padd_coef _ _ _ _ hp (lt_of_lt_of_le iE (fits e))).eqTrans ?_
  refine (Prf.eqTrans ?_ (coef_trunc hp hi).eqSymm)
  have read := digit_action h x hk iE
  have v := (Division.div_mod_of_lt (Common.pos_of_one_le hp) (coef_lt p x i hp)).andE₂
  ipra_cases (lt_or_le i k) as [low,high] with [h,hp,read,v,hi]
  · have a := read.eqTrans ((congrAp2 remF (mul_eq_zero_of_right (xw_coef_below hp low))
      (.eqRefl _)).eqTrans (rem_zero_left hp))
    exact (congrAp2 remF ((congrAdd (coef_trunc hp low) a).eqTrans (add_zero _)) (.eqRefl _)).eqTrans v
  · have eq := le_antisymm (Order.le_of_lt_succ hi) high
    have top := (full_coef_top (base h) (zero_lt_pw hp k)).eqTrans (monic_top _ _ _)
    have u := (coef_congr (.eqRefl p) (.eqRefl (xw p k)) eq).eqTrans top
    have a := read.eqTrans ((congrAp2 remF ((congrMul (.eqRefl _) u).eqTrans
      ((Common.mul_one_right _).eqTrans (coef_congr (.eqRefl _) (.eqRefl _) eq.eqSymm))) (.eqRefl _)).eqTrans v)
    have z := coef_high_zero hp (rem_pw_lt (X := x) hp) high
    exact (congrAp2 remF ((congrAdd z a).eqTrans (zero_add _)) (.eqRefl _)).eqTrans v

theorem trunc_next (h : Γ ⊢[PRAAx] valid p e W) (x : PTm n) (hk : Γ ⊢[PRAAx] lt k e) :
    Γ ⊢[PRAAx] plus p e (trunc p x k) (mul p e W (coef p x k) (xw p k)) ≐ trunc p x (succ k) := by
  have hp := pos h
  have span := le_trans hk (fits e)
  have u := lt_of_lt_of_le (rem_pw_lt (X := x) hp) (pw_le_pw_exp hp (le_succ_self k))
  have v := lt_congr (digit_scaled h x hk).eqSymm (.eqRefl _)
    (psmul_low hp (full_lt (base h) (zero_lt_pw hp k)) span)
  refine word_ext hp (padd_low hp u v span) (rem_pw_lt hp) ?_
  have digits : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ k)) ⟶
      coef (Syn.shift p) (Syn.shift (plus p e (trunc p x k)
        (mul p e W (coef p x k) (xw p k)))) (var 0) ≐
      coef (Syn.shift p) (Syn.shift (trunc p x (succ k))) (var 0)) := by
    ipra_enter [hi] with [h,hk] using [subst_valid,subst_plus,subst_trunc,subst_mul,subst_coef,subst_xw]
    exact trunc_digit h _ hk hi
  exact digits.allOpen.wk.impE .hyp0

#print axioms trunc_next
#print axioms digit_action
#print axioms trunc_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator
