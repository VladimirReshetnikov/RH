import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearRead

/-! # Rows of a line shear in the two column ranges -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (coef_zero_word)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k l t q X Y i j : PTm n}

theorem shear_width (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (hq : Γ ⊢[PRAAx] q ≐ l+t) : Γ ⊢[PRAAx] N ≐ one+q :=
  hn.eqTrans ((congrAdd hk (.eqRefl _)).eqTrans ((IPRA.add_assoc _ _ _).eqTrans
    (congrAdd (.eqRefl _) hq.eqSymm)))

theorem shear_restrict (X Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (hq : Γ ⊢[PRAAx] q ≐ l+t)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entry p N (shear p N q (horizontal p one l X Y)) i j ≐
      entry p k (shear p k l X) i j := by
  have u := le_trans Common.one_le_two hp
  have n' := shear_width hn hk hq
  have a := top_index hn hi
  have b := top_index hn hj
  ipra_cases (lt_or_le i one) as [top,lower] with [hp,u,n',hk,hq,a,b,hi,hj]
  · ipra_cases (lt_or_le j one) as [left,right] with [hp,u,n',hk,hq,a,hi,hj,top]
    · ipra_rw [le_antisymm (Order.le_of_lt_succ left) (zero_le _)] using [subst_entry]
      exact (fixesFirst_at (shear_first _ hp n') a).eqTrans (fixesFirst_at (shear_first _ hp hk) hi).eqSymm
    have j' := offset_lt hk hj right
    ipra_rw [eq_add_of_le right] using [subst_entry]
    exact (shear_above _ u n' top (top_index hq j')).eqTrans
      ((horizontal_left _ _ u top j').eqTrans (shear_above _ u hk top j').eqSymm)
  exact (shear_below _ hp n' a b lower).eqTrans ((unit_at hp a b).eqTrans
    ((unit_at hp hi hj).eqSymm.eqTrans (shear_below _ hp hk hi hj lower).eqSymm))

theorem shear_tail (Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l) (hq : Γ ⊢[PRAAx] q ≐ l+t)
    (hx : Γ ⊢[PRAAx] lt X (size p one l)) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] entry p N (shear p N q (horizontal p one l X Y)) i (k+j) ≐
      entry p k (vertical p one l t Y zero) i j := by
  have u := le_trans Common.one_le_two hp
  have n' := shear_width hn hk hq
  ipra_cases (lt_or_le i one) as [top,lower] with [hp,u,n',hn,hk,hq,hx,hi,hj]
  · have a := (congrAdd hk (.eqRefl j)).eqTrans (IPRA.add_assoc _ _ _)
    ipra_rw [a] using [subst_entry]
    exact (shear_above _ u n' top (bottom_index hq hj)).eqTrans
      ((horizontal_right _ _ u hx top).eqTrans (vertical_top _ _ u hk top hj).eqSymm)
  have a := top_index hn hi
  have b := bottom_index hn hj
  refine (shear_below _ hp n' a b lower).eqTrans ((unit_at hp a b).eqTrans ?_)
  have ne := Common.ne_of_lt (lt_of_lt_of_le hi (le_add_right k j))
  refine (eqb_of_ne (.impI (ne.wk.impE Prf.hyp0.eqSymm))).eqTrans ?_
  ipra_rw [eq_add_of_le lower] using [subst_entry]
  exact ((vertical_bottom _ _ u hk (offset_lt hk hi lower) hj).eqTrans (coef_zero_word u _)).eqSymm

#print axioms shear_restrict
#print axioms shear_tail

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
