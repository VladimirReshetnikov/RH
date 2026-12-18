import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangular
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Transposing rectangular concatenations -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t d F V : PTm n}

theorem transpose_zero (m d : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] transpose p m d zero ≐ zero := by
  refine ext hp (transpose_lt _ _ _ hp) (zero_lt _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_transpose,subst_entry]
  exact (transpose_at _ hp hi hj).eqTrans
    ((GRH.coef_zero_word hp _).eqTrans (GRH.coef_zero_word hp _).eqSymm)

theorem transpose_horizontal (V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hf : Γ ⊢[PRAAx] lt F (size p d m)) :
    Γ ⊢[PRAAx] transpose p d N (horizontal p d m F V) ≐
      vertical p m t d (transpose p d m F) (transpose p d t V) := by
  refine vertical_of_rows hp hn (transpose_lt _ _ _ hp) (transpose_lt _ _ _ hp) (transpose_lt _ _ _ hp) ?_ ?_
  · unfold matchesRows matchesRow
    ipra_enter [hi,hj] with [hp,hn] using [subst_entry,subst_transpose,subst_horizontal]
    ipra_rw [zero_add] using [subst_entry]
    exact (transpose_at _ hp (top_index hn hi) hj).eqTrans
      ((horizontal_left _ _ hp hj hi).eqTrans (transpose_at _ hp hi hj).eqSymm)
  · unfold matchesRows matchesRow
    ipra_enter [hi,hj] with [hp,hn,hf] using [subst_entry,subst_transpose,subst_horizontal,subst_size]
    exact (transpose_at _ hp (bottom_index hn hi) hj).eqTrans
      ((horizontal_right _ _ hp hf hj).eqTrans (transpose_at _ hp hi hj).eqSymm)

theorem transpose_vertical (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m+t) (hf : Γ ⊢[PRAAx] lt F (size p m d)) (hv : Γ ⊢[PRAAx] lt V (size p t d)) :
    Γ ⊢[PRAAx] transpose p N d (vertical p m t d F V) ≐
      horizontal p d m (transpose p m d F) (transpose p t d V) := by
  have r := (transpose_horizontal (transpose p t d V) hp hn (transpose_lt _ _ F hp)).eqTrans
    (vertical_eq _ _ _ _ (transpose_transpose hp hf) (transpose_transpose hp hv))
  exact (transpose_eq _ _ _ r.eqSymm).eqTrans
    (transpose_transpose hp (horizontal_lt hn (transpose_lt _ _ _ hp) (transpose_lt _ _ _ hp)))

#print axioms transpose_zero
#print axioms transpose_horizontal
#print axioms transpose_vertical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
