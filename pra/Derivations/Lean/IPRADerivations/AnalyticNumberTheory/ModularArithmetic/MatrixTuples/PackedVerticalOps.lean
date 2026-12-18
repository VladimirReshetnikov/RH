import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedVerticalByRows

/-! # Addition and right multiplication of vertical concatenations -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d F V G W : PTm n}

theorem vertical_components (hp : Γ ⊢[PRAAx] le one p)
    (hf : Γ ⊢[PRAAx] lt F (size p m d)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (hg : Γ ⊢[PRAAx] lt G (size p m d)) (hw : Γ ⊢[PRAAx] lt W (size p t d))
    (e : Γ ⊢[PRAAx] vertical p m t d F V ≐ vertical p m t d G W) :
    Γ ⊢[PRAAx] (F ≐ G) ⋏ (V ≐ W) := by
  refine .andI ((upper_vertical t V hp hf).eqSymm.eqTrans ?_)
    ((lower_vertical m F hp hv).eqSymm.eqTrans ?_)
  · ipra_rw [e] using [subst_upperPart]
    exact upper_vertical _ W hp hg
  · ipra_rw [e] using [subst_lowerPart]
    exact lower_vertical _ G hp hw

theorem vertical_mul_right (l d F V B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] mul p N l d (vertical p m t l F V) B ≐
      vertical p m t d (mul p m l d F B) (mul p t l d V B) := by
  refine vertical_of_rows hp hn (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_ ?_
  · unfold matchesRows matchesRow
    ipra_enter [hi,hj] with [hp,hn] using [subst_entry,subst_mul,subst_vertical]
    ipra_rw [zero_add] using [subst_entry]
    refine (mul_at _ _ _ hp (top_index hn hi) hj).eqTrans
      ((congrAp2 remF ?_ (.eqRefl _)).eqTrans (mul_at _ _ _ hp hi hj).eqSymm)
    unfold dot
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [ha] with [hp,hn,hi] using [subst_args,subst_vertical]
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans ((congrMul (vertical_top _ _ hp hn hi ha)
      (.eqRefl _)).eqTrans (factor_at _ _ _ _ _ _ _ _).eqSymm)
  · unfold matchesRows matchesRow
    ipra_enter [hi,hj] with [hp,hn] using [subst_entry,subst_mul,subst_vertical]
    refine (mul_at _ _ _ hp (bottom_index hn hi) hj).eqTrans
      ((congrAp2 remF ?_ (.eqRefl _)).eqTrans (mul_at _ _ _ hp hi hj).eqSymm)
    unfold dot
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [ha] with [hp,hn,hi] using [subst_args,subst_vertical]
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans ((congrMul (vertical_bottom _ _ hp hn hi ha)
      (.eqRefl _)).eqTrans (factor_at _ _ _ _ _ _ _ _).eqSymm)

theorem vertical_add (d F V G W : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) :
    Γ ⊢[PRAAx] add p N d (vertical p m t d F V) (vertical p m t d G W) ≐
      vertical p m t d (add p m d F G) (add p t d V W) := by
  refine vertical_of_rows hp hn (add_lt _ _ _ _ hp) (add_lt _ _ _ _ hp) (add_lt _ _ _ _ hp) ?_ ?_
  · unfold matchesRows matchesRow
    ipra_enter [hi,hj] with [hp,hn] using [subst_entry,subst_add,subst_vertical]
    ipra_rw [zero_add] using [subst_entry]
    exact (add_at _ _ hp (top_index hn hi) hj).eqTrans ((congrAp2 remF
      (congrAdd (vertical_top _ _ hp hn hi hj) (vertical_top _ _ hp hn hi hj)) (.eqRefl _)).eqTrans
        (add_at _ _ hp hi hj).eqSymm)
  · unfold matchesRows matchesRow
    ipra_enter [hi,hj] with [hp,hn] using [subst_entry,subst_add,subst_vertical]
    exact (add_at _ _ hp (bottom_index hn hi) hj).eqTrans ((congrAp2 remF
      (congrAdd (vertical_bottom _ _ hp hn hi hj) (vertical_bottom _ _ hp hn hi hj)) (.eqRefl _)).eqTrans
        (add_at _ _ hp hi hj).eqSymm)

#print axioms vertical_components
#print axioms vertical_mul_right
#print axioms vertical_add

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
