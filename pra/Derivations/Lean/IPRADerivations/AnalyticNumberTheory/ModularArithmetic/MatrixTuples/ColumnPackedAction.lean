import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPacking
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedColumnRead

/-! # Agreement of tuple action and column-major multiplication -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext coef_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (act act_lt act_digit subst_act cell column_digit rowValue rowData subst_rowData factor_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open PackedRectangle (entry subst_entry entry_digit dot subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i j : PTm n}

theorem packed_cell (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (matrix p N A) zero i j ≐ entry p N A i j :=
  (column_digit _ _ _ _ _ _ hp hi).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) (matrix_at A hp hj) (.eqRefl _)).eqTrans
      (entry_digit _ _ (le_trans Common.one_le_two hp) hi).eqSymm)

theorem vector_entry (p N u i : PTm n) : Γ ⊢[PRAAx] entry p N u i zero ≐ digit p u i := by
  unfold entry
  ipra_rw [zero_mul,zero_add] using [subst_digit]

theorem packed_dot (A u : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rowValue p N (matrix p N A) zero u i ≐ dot p N N A u i zero := by
  unfold rowValue dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hp,hi] using [subst_args,subst_rowData,subst_matrix]
  exact (factor_at _ _ _ _ _ _ _).eqTrans
    ((congrMul (packed_cell _ hp hi hj) (vector_entry _ _ _ _).eqSymm).eqTrans
      (PackedRectangle.factor_at _ _ _ _ _ _ _ _).eqSymm)

theorem packed_act_digit (A u : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] digit p (act p N (matrix p N A) zero u) i ≐
      digit p (PackedRectangle.mul p N N one A u) i := by
  have h := le_trans Common.one_le_two hp
  exact (act_digit _ _ _ _ _ _ hp hi).eqTrans
    ((congrAp2 remF (packed_dot _ _ hp hi) (.eqRefl _)).eqTrans
      ((PackedRectangle.mul_at _ _ _ h hi (le_refl one)).eqSymm.eqTrans (vector_entry _ _ _ _)))

theorem packed_act (N A u : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] act p N (matrix p N A) zero u ≐ PackedRectangle.mul p N N one A u := by
  have h := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N (matrix p N A) zero u)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (PackedRectangle.mul p N N one A u)) (var 0)) := by
    ipra_enter [hi] with [hp] using [subst_digit,subst_act,subst_matrix,PackedRectangle.subst_mul]
    exact packed_act_digit _ _ hp hi
  exact word_ext h (act_lt _ _ _ _ _ hp)
    (lt_congr (.eqRefl _) (Common.pw_one _) (PackedRectangle.mul_lt _ _ _ _ _ h)) (e.allOpen.wk.impE .hyp0)

#print axioms packed_cell
#print axioms packed_act

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
