import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalZeros

/-! Reconstruct the conjugate from its permitted entries.
The bounds use the original number of slots, even if there
are no free coordinates or no places. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

theorem restore_vector (p r k s a u y l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] isUnit p a) (hu : Γ ⊢[PRAAx] lt u (pw p (upper r k*s)))
    (h : Γ ⊢[PRAAx] adjacent p (dimension r k) s r k a (block p r k s u) y)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] column p (dimension r k) (block p r k s (read p r k s y)) l j ≐
      column p (dimension r k) y l j := by
  let N := dimension r k
  let v := block p r k s (read p r k s y)
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (column p N v l j)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (column p N y l j)) (var 0)) := by
    unfold v N
    ipra_enter [hi] with [hp,ha,hu,h,hl,hj] using [subst_digit,subst_column,subst_dimension,
      subst_block,subst_read,subst_adjacent,subst_isUnit,subst_upper]
    exact (column_digit _ _ _ _ _ _ hp hi).eqTrans
      ((restore_entry _ _ _ _ _ _ _ _ _ _ hp ha hu h hl hi hj).eqTrans
        (column_digit _ _ _ _ _ _ hp hi).eqSymm)
  exact word_ext (le_trans Common.one_le_two hp) (column_lt _ _ _ _ _ hp)
    (column_lt _ _ _ _ _ hp) (e.allOpen.wk.impE .hyp0)

theorem restore_block (p r k s a u y : PTm n) (f : Γ ⊢[PRAAx] field p (dimension r k))
    (ha : Γ ⊢[PRAAx] isUnit p a) (hu : Γ ⊢[PRAAx] lt u (pw p (upper r k*s)))
    (hy : Γ ⊢[PRAAx] lt y (volume p (dimension r k) s))
    (h : Γ ⊢[PRAAx] adjacent p (dimension r k) s r k a (block p r k s u) y) :
    Γ ⊢[PRAAx] block p r k s (read p r k s y) ≐ y := by
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  refine columns_ext _ _ _ _ _ hp hn (layout_lt _ _ _ _ _ _ hp hn) hy ?_
  unfold columnsAgree
  ipra_enter [hl,hj] with [hp,ha,hu,h] using [subst_column,subst_dimension,subst_block,
    subst_read,subst_adjacent,subst_isUnit,subst_upper]
  exact restore_vector _ _ _ _ _ _ _ _ _ hp ha hu h hl hj

#print axioms restore_block

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
