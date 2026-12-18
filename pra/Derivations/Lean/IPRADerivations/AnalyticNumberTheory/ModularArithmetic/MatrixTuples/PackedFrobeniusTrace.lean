import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrobenius

/-! # Both trace expressions for the Frobenius pairing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (rem_sum_congr rem_eq_of_eq_rem)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d X Y i j : PTm n}

private def diagonalEntry : PTm 2 :=
  entry (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0) (var 0)

def trace (p d A : PTm n) := rem (ap2 (sumF diagonalEntry) d (pairT p (pairT d A))) p

ipra_subst trace [rem]

theorem trace_eq (p d : PTm n) (e : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] trace p d X ≐ trace p d Y := by
  ipra_rw [e] using [subst_trace]

private theorem diagonalEntry_at (p d A i : PTm n) :
    Γ ⊢[PRAAx] inst2 diagonalEntry i (pairT p (pairT d A)) ≐ entry p d A i i := by
  ipra_eval [diagonalEntry,subst_entry]

private theorem pair_row (m X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 (oB pairTerm) j (pairT m (pairData p m X Y)) ≐
      dot p d m (transpose p m d X) Y j j := by
  refine (oB_at _ _ _ _).eqTrans ?_
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hj] using [subst_pairData,subst_args,subst_transpose]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact (pairTerm_at _ _ _ _ _ _).eqTrans ((congrMul (transpose_at _ hp hj hi).eqSymm
    (.eqRefl _)).eqTrans (factor_at _ _ _ _ _ _ _ _).eqSymm)

private theorem pair_column (d X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] inst2 (pB pairTerm) i (pairT d (pairData p m X Y)) ≐
      dot p m d Y (transpose p m d X) i i := by
  refine (pB_at _ _ _ _).eqTrans ?_
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hp,hi] using [subst_pairData,subst_args,subst_transpose]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact (pairTerm_at _ _ _ _ _ _).eqTrans ((IPRA.mul_comm _ _).eqTrans
    ((congrMul (.eqRefl _) (transpose_at _ hp hj hi).eqSymm).eqTrans (factor_at _ _ _ _ _ _ _ _).eqSymm))

theorem frobenius_trace (m d X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] frobenius p m d X Y ≐ trace p d (mul p d m d (transpose p m d X) Y) := by
  refine (congrAp2 remF (pair_rows _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  unfold trace
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hp) ?_
  ipra_enter [hj] with [hp] using [subst_pairData,subst_mul,subst_transpose]
  exact (congrAp2 remF (pair_row _ _ _ hp hj) (.eqRefl _)).eqTrans
    (rem_eq_of_eq_rem (Common.pos_of_one_le hp)
      ((diagonalEntry_at _ _ _ _).eqTrans (mul_at _ _ _ hp hj hj))).eqSymm

theorem frobenius_trace_swap (m d X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] frobenius p m d X Y ≐ trace p m (mul p m d m Y (transpose p m d X)) := by
  refine (congrAp2 remF (pair_columns _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  unfold trace
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hp) ?_
  ipra_enter [hi] with [hp] using [subst_pairData,subst_mul,subst_transpose]
  exact (congrAp2 remF (pair_column _ _ _ hp hi) (.eqRefl _)).eqTrans
    (rem_eq_of_eq_rem (Common.pos_of_one_le hp)
      ((diagonalEntry_at _ _ _ _).eqTrans (mul_at _ _ _ hp hi hi))).eqSymm

#print axioms frobenius_trace
#print axioms frobenius_trace_swap

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
