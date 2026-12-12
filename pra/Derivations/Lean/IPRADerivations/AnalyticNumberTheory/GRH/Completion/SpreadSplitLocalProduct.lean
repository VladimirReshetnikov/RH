import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainLevel

/-! Only a single matrix of the tuple is visible at each place.
Multiplication respects equality at that place even when all
the other matrices in the two tuples differ. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def slice (p N l w : PTm n) := digit (base p N) w l

ipra_subst slice [subst_digit]

theorem product_sum (p N l i j a b c d : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (left : Γ ⊢[PRAAx] slice p N l a ≐ slice p N l c)
    (right : Γ ⊢[PRAAx] slice p N l b ≐ slice p N l d) :
    Γ ⊢[PRAAx] rowValue p N a l (column p N b l j) i ≐
      rowValue p N c l (column p N d l j) i := by
  unfold rowValue
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,left,right] using [subst_rowData,subst_column,subst_slice]
  ipra_rw [factor_at,factor_at,column_digit _ _ _ _ _ _ hp hk,column_digit _ _ _ _ _ _ hp hk]
    using [subst_cell,subst_digit,subst_column]
  unfold cell
  unfold slice at left right
  ipra_rw [left,right] using [subst_digit]

def columnEqual (p N l a b j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    cell (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift l) (var 0) (Syn.shift j) ≐
    cell (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift l) (var 0) (Syn.shift j))

ipra_subst columnEqual [Syn.subst_shift,Syn.shift_subst]

theorem same_column (p N l a b j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] columnEqual p N l a b j) :
    Γ ⊢[PRAAx] column p N a l j ≐ column p N b l j := by
  have digits : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (column p N a l j)) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (column p N b l j)) (var 0)) := by
    ipra_enter [hi] with [hp] using [subst_digit,subst_column]
    exact (column_digit _ _ _ _ _ _ hp hi).eqTrans
      ((e.allOpen.wk.impE hi).eqTrans (column_digit _ _ _ _ _ _ hp hi).eqSymm)
  exact SourceCoefficientReductionRadix.eq_of_digits _ _ _ _ (le_trans Common.one_le_two hp)
    (column_lt _ _ _ _ _ hp) (column_lt _ _ _ _ _ hp) (digits.allOpen.wk.impE .hyp0)

theorem product_slice (p N s l : PTm n) {a b c d : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) (hl : Γ ⊢[PRAAx] lt l s)
    (left : Γ ⊢[PRAAx] slice p N l a ≐ slice p N l c)
    (right : Γ ⊢[PRAAx] slice p N l b ≐ slice p N l d) :
    Γ ⊢[PRAAx] slice p N l (product p N s a b) ≐ slice p N l (product p N s c d) := by
  refine matrix_of_columns _ _ _ _ _ hp hn ?_
  unfold columnsAgree
  ipra_enter [hj] with [hp,hl,left,right] using [subst_slice,subst_column,subst_product]
  refine same_column _ _ _ _ _ _ hp ?_
  unfold columnEqual
  ipra_enter [hi] with [hp,hl,hj,left,right] using [subst_slice,subst_product,subst_cell]
  ipra_rw [product_cell _ _ _ _ _ _ _ _ hp hl hi hj,product_cell _ _ _ _ _ _ _ _ hp hl hi hj]
    using [subst_cell,subst_column,subst_rowValue]
  exact congrAp2 remF (product_sum _ _ _ _ _ _ _ _ _ hp left right) (.eqRefl _)

#print axioms product_sum
#print axioms product_slice

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
