import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualInversion

/-! If the products Aᵢⱼ Bⱼᵢ are concentrated at one column
of one row, the trace at that place reads the surviving value
modulo p. A zero value also covers disjoint support. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (args subst_args indicator)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowPoint (p N a b l i c x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    cell (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift l) (Syn.shift i) (var 0) *
    cell (Syn.shift p) (Syn.shift N) (Syn.shift b) (Syn.shift l) (var 0) (Syn.shift i) ≐
      eqb (Syn.shift c) (var 0) * Syn.shift x)

def placePoint (p N a b l r c x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rowPoint (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift b) (Syn.shift l)
      (var 0) (Syn.shift c) (eqb (Syn.shift r) (var 0) * Syn.shift x))

ipra_subst rowPoint [Syn.subst_shift,Syn.shift_subst]
ipra_subst placePoint [Syn.subst_shift,Syn.shift_subst]

theorem at_row_point (p N a b l i c x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] lt c N) (h : Γ ⊢[PRAAx] rowPoint p N a b l i c x) :
    Γ ⊢[PRAAx] rowValue p N a l (column p N b l i) i ≐ x := by
  refine Prf.eqTrans ?_ (sum_delta (var 1) (x := x) hc)
  unfold rowValue
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hp] using [subst_rowData,subst_column]
  ipra_rw [factor_at,column_digit _ _ _ _ _ _ hp hj,indicator] using [subst_digit,subst_cell]
  exact h.allOpen.wk.impE hj

theorem at_place_point (p N s a b l r c x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (h : Γ ⊢[PRAAx] placePoint p N a b l r c x) :
    Γ ⊢[PRAAx] rem (diagonalSum p N (product p N s a b) l) p ≐ rem x p := by
  refine Prf.eqTrans ?_ (congrAp2 remF (sum_delta (var 1) (x := x) hr) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hi] with [hp,hl,hc] using [subst_args,subst_product]
  have e := at_row_point _ _ _ _ _ _ _ _ hp hc (h.allOpen.wk.impE hi)
  ipra_rw [diagonal_at,product_cell _ _ _ _ _ _ _ _ hp hl hi hi,e,indicator]
    using [subst_cell,subst_rowValue]
  exact rem_rem' _ (Common.pos_of_two_le hp)

#print axioms at_row_point
#print axioms at_place_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
