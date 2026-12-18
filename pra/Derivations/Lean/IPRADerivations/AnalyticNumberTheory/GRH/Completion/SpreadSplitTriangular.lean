import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayout
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularAffine

/-! A strictly upper triangular perturbation of the identity
acts by a permutation. At the last nonzero digit of a kernel
word, the perturbation contributes zero to the row. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def strictRow (p N a l i : PTm n) :=
  Fm.all (le (var 0) (Syn.shift i) ⟶
    cell (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift l) (Syn.shift i) (var 0) ≐ zero)

def strictAt (p N a l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    strictRow (Syn.shift p) (Syn.shift N) (Syn.shift a) (Syn.shift l) (var 0))

ipra_subst strictRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst strictAt [Syn.subst_shift,Syn.shift_subst]

theorem leading_term (p N a l u j : PTm n)
    (h : Γ ⊢[PRAAx] strictAt p N a l)
    (hg : Γ ⊢[PRAAx] lt (topGap p u N) N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N a l (wdeg p u N) j * digit p u j ≐ zero := by
  ipra_cases (lt_or_le (wdeg p u N) j) as [above,low] with [hg,hj,h]
  · exact mul_eq_zero_of_right (deg_above_wdeg hg above hj)
  · ipra_specialize h at (wdeg p u N) as row with [deg_lt hg] using [strictAt,subst_strictRow]
    ipra_specialize row at j as e with [low] using [strictRow,subst_cell]
    exact mul_eq_zero_of_left e

theorem leading_zero (p N a l u : PTm n)
    (h : Γ ⊢[PRAAx] strictAt p N a l) (hg : Γ ⊢[PRAAx] lt (topGap p u N) N) :
    Γ ⊢[PRAAx] rowValue p N a l u (wdeg p u N) ≐ zero := by
  unfold rowValue
  refine Prf.eqTrans ?_ (sum_zeroB N u)
  refine sum_congr_bounded _ _ _ _ N ?_
  ipra_enter [hj] with [h,hg] using [subst_rowData,subst_strictAt,wdeg,topGap,Search.mu,subst_ap2]
  rw [SumTactics.inst2_zero]
  exact (factor_at _ _ _ _ _ _ _).eqTrans (leading_term _ _ _ _ _ _ h hg hj)

theorem strict_kernel (p N s a l u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hu : Γ ⊢[PRAAx] lt u (pw p N))
    (h : Γ ⊢[PRAAx] strictAt p N a l)
    (v : Γ ⊢[PRAAx] vanishes p N (affine p N s a) l u ≐ one) :
    Γ ⊢[PRAAx] u ≐ zero := by
  ipra_cases (lt_or_le (topGap p u N) N) as [hg,done] with [hp,hl,hu,h,v]
  · have e := (added_row p N s (identity p N s) a l u _ hp hl (deg_lt hg)).eqSymm.eqTrans
      (read_row _ _ _ _ _ _ v (deg_lt hg))
    ipra_rw [leading_zero _ _ _ _ _ h hg,add_zero,identity_row _ _ _ _ _ _ hp hl (deg_lt hg)] at e
      using [subst_rowValue,subst_digit]
    exact .botE _ ((deg_top hg).impE ((Euler.rem_small hp (Euler.rem_lt hp _)).eqSymm.eqTrans e))
  · exact word_zero_of_gap (le_trans Common.one_le_two hp) hu done

#print axioms leading_zero
#print axioms strict_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
