import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPacking

/-! # Appending a vector to the packed list of columns

On inputs supported in the old positions, adding the last
column leaves the matrix action unchanged. This gives the
extension criterion on the actual codes. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i t u v a j : PTm n}

theorem old_cell (t v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le i N) (ha : Γ ⊢[PRAAx] lt a N) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] cell p N (matrix p N (append (pw p N) i t v)) zero a j ≐
      cell p N (matrix p N t) zero a j := by
  have bound := lt_of_lt_of_le hj hi
  have col := (matrix_at (append (pw p N) i t v) hp bound).eqTrans
    ((Foundations.RuntimeWordAppend.digit_before _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp) N)
      hj).eqTrans (matrix_at _ hp bound).eqSymm)
  exact (column_digit _ _ _ _ _ _ hp ha).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) col (.eqRefl _)).eqTrans (column_digit _ _ _ _ _ _ hp ha))

theorem old_row (t v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le i N) (hu : Γ ⊢[PRAAx] lt u (pw p i)) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] rowValue p N (matrix p N (append (pw p N) i t v)) zero u a ≐
      rowValue p N (matrix p N t) zero u a := by
  unfold rowValue
  apply sum_congr_bounded
  ipra_enter [_hj] with [hp,hi,hu,ha] using [subst_matrix,subst_append,subst_rowData]
  ipra_rw [factor_at,factor_at] using [subst_cell,subst_digit,subst_matrix,subst_append]
  ipra_scope j sh Δ shifting [i]
  ipra_cases (lt_or_le j i') as [earlier,later] with [hp,hi,hu,ha]
  · exact congrMul (old_cell _ _ hp hi ha earlier) (.eqRefl _)
  · have z := coef_high_zero (le_trans Common.one_le_two hp) hu later
    exact (mul_eq_zero_of_right z).eqTrans (mul_eq_zero_of_right z).eqSymm

theorem old_action (t v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le i N) (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] act p N (matrix p N (append (pw p N) i t v)) zero u ≐
      act p N (matrix p N t) zero u := by
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N (matrix p N (append (pw p N) i t v)) zero u)) (var 0) ≐
        digit (Syn.shift p) (Syn.shift (act p N (matrix p N t) zero u)) (var 0)) := by
    ipra_enter [ha] with [hp,hi,hu] using [subst_act,subst_matrix,subst_append,subst_digit]
    exact (act_digit _ _ _ _ _ _ hp ha).eqTrans ((congrAp2 remF
      (old_row _ _ hp hi hu ha) (.eqRefl _)).eqTrans (act_digit _ _ _ _ _ _ hp ha).eqSymm)
  exact word_ext (le_trans Common.one_le_two hp) (act_lt _ _ _ _ _ hp)
    (act_lt _ _ _ _ _ hp) (h.allOpen.wk.impE .hyp0)

theorem append_read (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (ok : Γ ⊢[PRAAx] independent p N (matrix p N (append (pw p N) i t v)) zero (succ i)) :
    Γ ⊢[PRAAx] independent p N (matrix p N t) zero i ⋏
      outsideSpan p N (matrix p N t) zero i v := by
  have bound := le_of_lt hi
  refine .andI ?_ ?_
  · have h := drop_last hp ok
    unfold independent
    ipra_enter [hu,z] with [h,hp,bound] using [subst_independent,subst_vanishes,subst_matrix,subst_append]
    refine independent_at h hu (all_rows _ _ _ _ _ ?_)
    ipra_enter [ha] with [hp,bound,hu,z] using [subst_rowValue,subst_matrix,subst_append,subst_vanishes]
    exact (congrAp2 remF (old_row _ _ hp bound hu ha) (.eqRefl _)).eqTrans (read_row _ _ _ _ _ _ z ha)
  · have no := new_column hp hi ok
    ipra_rw [last_column hp hi ht hv] at no using [subst_outsideSpan]
    unfold outsideSpan neg
    ipra_enter [hu,eq] with [hp,bound,no] using [subst_outsideSpan,subst_act,subst_matrix,subst_append]
    exact (outsideSpan_at no hu).impE ((old_action _ _ hp bound hu).eqTrans eq)

theorem append_make (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (ht : Γ ⊢[PRAAx] lt t (pw (pw p N) i)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (h : Γ ⊢[PRAAx] independent p N (matrix p N t) zero i)
    (no : Γ ⊢[PRAAx] outsideSpan p N (matrix p N t) zero i v) :
    Γ ⊢[PRAAx] independent p N (matrix p N (append (pw p N) i t v)) zero (succ i) := by
  have bound := le_of_lt hi
  have h₂ := hp.andE₁
  refine extend hp hi ?_ ?_
  · unfold independent
    ipra_enter [hu,z] with [h,h₂,bound] using [subst_independent,subst_vanishes,subst_matrix,subst_append]
    refine independent_at h hu (all_rows _ _ _ _ _ ?_)
    ipra_enter [ha] with [h₂,bound,hu,z] using [subst_rowValue,subst_matrix,subst_append,subst_vanishes]
    exact (congrAp2 remF (old_row _ _ h₂ bound hu ha).eqSymm (.eqRefl _)).eqTrans
      (read_row _ _ _ _ _ _ z ha)
  · ipra_rw [last_column h₂ hi ht hv] using [subst_outsideSpan]
    unfold outsideSpan neg
    ipra_enter [hu,eq] with [h₂,bound,no] using [subst_outsideSpan,subst_act,subst_matrix,subst_append]
    exact (outsideSpan_at no hu).impE ((old_action _ _ h₂ bound hu).eqSymm.eqTrans eq)

#print axioms append_make
#print axioms append_read

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
