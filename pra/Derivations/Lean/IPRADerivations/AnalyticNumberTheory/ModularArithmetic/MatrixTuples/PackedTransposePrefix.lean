import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedExtendedColumn

/-! # Transposing a prefix of the columns

The transpose of the first m columns of Hᵀ A is the transpose
of the first m columns of A multiplied by H. Neither input needs
a bound on the number of high columns. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d k i j : PTm n}

theorem transpose_add_prefix (d A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] transpose p d m (add p d k A B) ≐
      add p m d (transpose p d m A) (transpose p d m B) := by
  refine ext hp (transpose_lt _ _ _ hp) (add_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hm] using [subst_entry,subst_transpose,subst_add]
  refine (transpose_at _ hp hi hj).eqTrans ((add_at _ _ hp hj (lt_of_lt_of_le hi hm)).eqTrans ?_)
  exact ((add_at _ _ hp hi hj).eqTrans (congrAp2 remF
    (congrAdd (transpose_at _ hp hi hj) (transpose_at _ hp hi hj)) (.eqRefl _))).eqSymm

theorem dot_transpose_swap (l H A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] dot p d l (transpose p l d H) A j i ≐
      dot p m l (transpose p l m A) H i j := by
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [hp,hi,hj] using [subst_args,subst_transpose]
  refine (factor_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (factor_at _ _ _ _ _ _ _ _).eqSymm)
  exact (congrMul (transpose_at _ hp hj ha) (.eqRefl _)).eqTrans
    ((IPRA.mul_comm _ _).eqTrans (congrMul (transpose_at _ hp hi ha).eqSymm (.eqRefl _)))

theorem transpose_mul_prefix (l d H A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] transpose p d m (mul p d l k (transpose p l d H) A) ≐
      mul p m l d (transpose p l m A) H := by
  refine ext hp (transpose_lt _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hm] using [subst_entry,subst_transpose,subst_mul]
  refine (transpose_at _ hp hi hj).eqTrans ((mul_at _ _ _ hp hj (lt_of_lt_of_le hi hm)).eqTrans ?_)
  exact (congrAp2 remF (dot_transpose_swap _ _ _ hp hi hj) (.eqRefl _)).eqTrans
    (mul_at _ _ _ hp hi hj).eqSymm

theorem transpose_extended (a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i (candidates p m d j)) :
    Γ ⊢[PRAAx] transpose p d m (extended p m d j a i) ≐ transpose p d m i := by
  refine ext hp (transpose_lt _ _ _ hp) (transpose_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hs,hr] with [hp,hi] using [subst_entry,subst_transpose,subst_extended,subst_candidates]
  exact (transpose_at _ hp hr hs).eqTrans ((entry_extended _ hp hi hs
    (lt_of_lt_of_le hr (le_add_right _ _))).eqTrans (transpose_at _ hp hr hs).eqSymm)

theorem transpose_advance (m d j a H i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] transpose p d m (advance p m d j a H i) ≐
      mul p m d d (transpose p d m i) H :=
  (transpose_extended a hp (scaled_lt m d j H i hp)).eqTrans
    (transpose_mul_prefix d d H i hp (le_add_right _ _))

#print axioms transpose_add_prefix
#print axioms transpose_mul_prefix
#print axioms transpose_advance

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
