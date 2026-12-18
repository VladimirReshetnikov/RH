import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLastRow

/-! # The first row determines an intertwiner uniformly across last-row changes

The Krylov basis sees the last row only after its final step.
Thus the same reconstruction works for both matrices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d A B C X Y i : PTm n}

theorem cyclicRows_same_row (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] sameHead p N A B)
    (v : Γ ⊢[PRAAx] hessenberg p N B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] row p N N (cyclicRows p N A) i ≐ row p N N (cyclicRows p N B) i := by
  have u := le_trans Common.one_le_two hp
  have hn : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _) hi
  have e := sameHead_left u h (unitLower_last (cyclicRows_lower hp v) hn)
  ipra_induct_upto i using [subst_row,subst_cyclicRows]
  · exact (cyclicRows_start _ u hn).eqTrans (cyclicRows_start _ u hn).eqSymm
  ipra_step [ih,hj] with [u,hi,e] using [subst_row,subst_cyclicRows,subst_sameHead,subst_mul]
  have a := lt_of_le_of_lt hj hi
  have b := le_of_lt a
  refine (cyclicRows_step _ u a).eqTrans (Prf.eqTrans ?_
    ((sameHead_at e a).eqTrans (cyclicRows_step _ u a).eqSymm))
  exact (row_mul _ _ _ _ u b).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans
    (row_mul _ _ _ _ u b).eqSymm)

theorem cyclicRows_same (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] sameHead p N A B)
    (v : Γ ⊢[PRAAx] hessenberg p N B) :
    Γ ⊢[PRAAx] cyclicRows p N A ≐ cyclicRows p N B := by
  have u := le_trans Common.one_le_two hp
  refine ext_rows u (cyclicRows_lt _ _ u) (cyclicRows_lt _ _ u) ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,h,v] using [subst_row,subst_cyclicRows,subst_sameHead,subst_hessenberg]
  exact cyclicRows_same_row hp h v hi

theorem cyclicRows_mul (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hx : Γ ⊢[PRAAx] lt X (size p N d))
    (e : Γ ⊢[PRAAx] mul p N N d A X ≐ mul p N d d X C) :
    Γ ⊢[PRAAx] mul p N N d (cyclicRows p N A) X ≐ krylov p N d C (row p N d X zero) := by
  have u := le_trans Common.one_le_two hp
  refine (krylov_mul _ u (row_lt _ _ _ _ u) e).eqTrans ?_
  have a := (row_mul _ _ _ _ u hn).eqSymm.eqTrans (row_eq _ _ _ _ (unit_mul hp hx))
  unfold pullRow
  ipra_rw [a] using [subst_krylov]

theorem hessenberg_unique (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] sameHead p N A B) (v : Γ ⊢[PRAAx] hessenberg p N B)
    (hx : Γ ⊢[PRAAx] lt X (size p N d)) (hy : Γ ⊢[PRAAx] lt Y (size p N d))
    (a : Γ ⊢[PRAAx] mul p N N d A X ≐ mul p N d d X C)
    (b : Γ ⊢[PRAAx] mul p N N d B Y ≐ mul p N d d Y C)
    (r : Γ ⊢[PRAAx] row p N d X zero ≐ row p N d Y zero) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have k := (frameInverse_spec (cyclicRows_frame hp v)).andE₂
  refine (frame_recovers hp k hx).eqSymm.eqTrans ((mul_eq _ _ _ _ (.eqRefl _) ?_).eqTrans
    (frame_recovers hp k hy))
  refine (mul_eq _ _ _ _ (cyclicRows_same hp h v).eqSymm (.eqRefl _)).eqTrans
    ((cyclicRows_mul hp hn hx a).eqTrans (Prf.eqTrans ?_ (cyclicRows_mul hp hn hy b).eqSymm))
  ipra_rw [r] using [subst_krylov]

#print axioms cyclicRows_same
#print axioms hessenberg_unique

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
