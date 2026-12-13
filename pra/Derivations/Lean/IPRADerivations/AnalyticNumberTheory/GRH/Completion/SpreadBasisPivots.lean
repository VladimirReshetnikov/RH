import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPivotHistory
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalSpanRankBound
import IPRADerivations.Core.InductTactics

/-! Retain the literal pivot columns, in order. If the first M
columns form a known matrix, the split between its pivots and the
new ones is exactly its computed rank. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPivotColumnRestriction (retainedCount retainedColumn retained_count
  restricted_lookup restricted_shape restrictColumns subst_restrictColumns)
open GaussianRationalPivotHistoryCount (markedBody)
open GaussianRationalRankNullityCriterion (rank finalHistory subst_finalHistory subst_rank)
open GaussianRationalRowElimination (shape)
open GaussianRationalSpanRankBound (retained_full_rank)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel_spec rank_mono rank_lt_of_kept)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)
open SpreadPivotHistory (initial_rank)
open SpreadPivotPrefix (samePrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A v N : PTm n)

def chosen := restrictColumns A v N (finalHistory A v N)
def index (j : PTm n) := retainedColumn (finalHistory A v N) N j

ipra_subst chosen [subst_restrictColumns,subst_finalHistory]
ipra_subst index [subst_sel,subst_finalHistory]

theorem basis (hA : Γ ⊢[PRAAx] shape A v N) (k : PTm n)
    (hr : Γ ⊢[PRAAx] rank A v N ≐ k) :
    Γ ⊢[PRAAx] shape (chosen A v N) v k ⋏ rank (chosen A v N) v k ≐ k := by
  have e := (retained_count (finalHistory A v N) N).eqTrans hr
  ipra_rw [e.eqSymm] using [GaussianRationalRowElimination.subst_shape,subst_rank]
  exact .andI (restricted_shape _ _ _ _) (retained_full_rank A v N hA)

theorem original (i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (rank A v N)) :
    Γ ⊢[PRAAx] cell (chosen A v N) i j ≐ cell A i (index A v N j) :=
  restricted_lookup _ _ _ _ i j hi
    (lt_congr (.eqRefl _) (retained_count (finalHistory A v N) N).eqSymm hj)

theorem pivot_bounds (j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rank A v N)) :
    Γ ⊢[PRAAx] lt (index A v N j) N :=
  (sel_spec markedBody (lt_congr (.eqRefl _) (retained_count (finalHistory A v N) N).eqSymm hj)).andE₁

theorem split_at (B M s j : PTm n) (h : Γ ⊢[PRAAx] samePrefix A B v M)
    (hj : Γ ⊢[PRAAx] lt j (rank B v (M+s))) :
    let x := index B v (M+s) j
    Γ ⊢[PRAAx] (lt j (rank A v M) ⟶ lt x M) ⋏ (le (rank A v M) j ⟶ le M x) := by
  intro x
  let H := finalHistory B v (M+s)
  have cut := (retained_count H M).eqTrans (initial_rank A B v M s h)
  have pick := sel_spec markedBody (lt_congr (.eqRefl _) (retained_count H (M+s)).eqSymm hj)
  have atX := pick.andE₂.andE₂
  have kept := pick.andE₂.andE₁
  ipra_cases (lt_or_le x M) as [before,after] with [cut,atX,kept]
  · have early := lt_congr atX cut (rank_lt_of_kept markedBody kept before)
    exact .andI (.impI before.wk) (.impI (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le early.wk Prf.hyp0))))
  · have late := le_congr cut atX (rank_mono markedBody after H)
    exact .andI (.impI (.botE _ (lt_irrefl _ _ (lt_of_lt_of_le Prf.hyp0 late.wk)))) (.impI after.wk)

#print axioms basis
#print axioms original
#print axioms pivot_bounds
#print axioms split_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
