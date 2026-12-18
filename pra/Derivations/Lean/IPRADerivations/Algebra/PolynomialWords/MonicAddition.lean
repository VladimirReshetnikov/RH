import IPRADerivations.Algebra.PolynomialWords.LinearRoots
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Separating the leading term of a monic word -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N e w i : PTm n}

private theorem append_monic_digit (hp : Γ ⊢[PRAAx] le two p)
    (hw : Γ ⊢[PRAAx] lt w (pw p e)) (he : Γ ⊢[PRAAx] lt e N)
    (hi : Γ ⊢[PRAAx] lt i (succ e)) :
    Γ ⊢[PRAAx] coef p (padd p N w (xw p e)) i ≐ coef p (fullWord p e w) i := by
  have pos := le_trans Common.one_le_two hp
  refine (padd_coef _ _ _ _ pos (lt_of_lt_of_le hi he)).eqTrans ?_
  ipra_cases (lt_or_le i e) as [small,high] with [hp,hw,hi,pos]
  · refine Prf.eqTrans ?_ ((full_coef_below pos small).eqTrans (monic_coef pos small)).eqSymm
    exact (congrAp2 remF ((congrAdd (.eqRefl _) (xw_coef_below pos small)).eqTrans (add_zero _))
      (.eqRefl _)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le pos) (coef_lt _ _ _ pos)).andE₂
  have eq := le_antisymm (Order.le_of_lt_succ hi) high
  ipra_rw [eq] using [subst_coef]
  have top := (full_coef_top hp (zero_lt_pw pos e)).eqTrans (monic_top _ _ _)
  refine Prf.eqTrans ?_ ((full_coef_top hp hw).eqTrans (monic_top _ _ _)).eqSymm
  exact (congrAp2 remF ((congrAdd (coef_high_zero pos hw (le_refl e)) top).eqTrans (zero_add _))
    (.eqRefl _)).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le pos) hp).andE₂

theorem padd_monic (hp : Γ ⊢[PRAAx] le two p) (hw : Γ ⊢[PRAAx] lt w (pw p e))
    (he : Γ ⊢[PRAAx] lt e N) :
    Γ ⊢[PRAAx] padd p N w (xw p e) ≐ fullWord p e w := by
  have pos := le_trans Common.one_le_two hp
  have low := lt_of_lt_of_le hw (pw_le_pw_exp pos (le_succ_self e))
  refine word_ext pos (padd_low pos low (full_lt hp (zero_lt_pw pos e)) he) (full_lt hp hw) ?_
  simp only [shf_padd,shf_fullWord,shf_zero,shift_succ'']
  have s := Order.shift_lt hw
  simp only [Syn.shift,pw,subst_ap2] at s
  exact append_monic_digit (shift_two_le hp).wk s.wk
    (Order.shift_lt he).wk .hyp0

#print axioms padd_monic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
