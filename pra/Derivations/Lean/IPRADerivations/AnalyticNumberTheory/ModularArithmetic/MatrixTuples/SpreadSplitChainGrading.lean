import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularGraded
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotent
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitDiagonalEdge

/-! # The chain grading of the strict upper blocks

The central coordinate and all extra coordinates have the same
level. A strict upper block raises the level. The chain matrix
returns by exactly one level. -/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra exports
open SpreadSingular (cell subst_cell increasing backStep)
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadKrylov (cut_before cut_after)
open SpreadSplit.Dilation (block subst_block chain_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k s i j l u : PTm n}

def grade : PTm 2 :=
  chainLevel (fstT (var 1)) (fromBlock (fstT (var 1)) (sndT (var 1)) (var 0))

theorem grade_at (r k i : PTm n) :
    Γ ⊢[PRAAx] inst2 grade i (pairT r k) ≐ chainLevel r (fromBlock r k i) := by
  ipra_eval [grade,subst_chainLevel,subst_fromBlock]

private theorem early_grade (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (e : Γ ⊢[PRAAx] lt (inst2 grade i (pairT r k)) r) :
    Γ ⊢[PRAAx] i ≐ inst2 grade i (pairT r k) := by
  ipra_rw [grade_at] at e
  exact (from_block _ _ _ hi).andE₂.eqSymm.eqTrans
    ((early_position _ _ _ e).eqTrans (grade_at _ _ _).eqSymm)

private theorem late_grade (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (e : Γ ⊢[PRAAx] lt r (inst2 grade i (pairT r k))) :
    Γ ⊢[PRAAx] i ≐ inst2 grade i (pairT r k)+k := by
  ipra_rw [grade_at] at e
  exact (from_block _ _ _ hi).andE₂.eqSymm.eqTrans
    ((late_position _ _ _ e).eqTrans (congrAdd (grade_at _ _ _).eqSymm (.eqRefl _)))

theorem strict_grade (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k)) (e : Γ ⊢[PRAAx] strict r k i j) :
    Γ ⊢[PRAAx] lt (inst2 grade i (pairT r k)) (inst2 grade j (pairT r k)) := by
  have a := from_block _ _ _ hi
  have b := from_block _ _ _ hj
  have first := le_congr (grade_at _ _ _).eqSymm a.andE₂ (level_bounds _ _ _ a.andE₁).andE₁
  have last := le_congr b.andE₂ (congrAdd (grade_at _ _ _).eqSymm (.eqRefl _))
    (level_bounds _ _ _ b.andE₁).andE₂
  ipra_cases e.andE₂ as [early,late] with [hi,hj,e,first,last]
  · ipra_cases (lt_or_le (inst2 grade j (pairT r k)) r) as [a,b] with [hj,early,first,e]
    · exact lt_of_le_of_lt first (lt_congr (.eqRefl _) (early_grade hj a) e.andE₁)
    exact lt_of_lt_of_le (lt_of_le_of_lt first early) b
  have high := lt_of_lt_of_le (show _ ⊢[PRAAx] lt (r+k) j from late) last
  ipra_cases (lt_or_le r (inst2 grade i (pairT r k))) as [a,b] with [hi,e,high,last]
  · ipra_le! with [late_grade hi a,e.andE₁,last]
  ipra_le! with [b,high]

private theorem block_increasing_at (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p (upper r k*s)))
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (e : Γ ⊢[PRAAx] le (inst2 grade j (pairT r k)) (inst2 grade i (pairT r k))) :
    Γ ⊢[PRAAx] cell p (dimension r k) (block p r k s u) l i j ≐ zero := by
  ipra_cases (eq_or_ne (blockIndex r k i j) (upper r k)) as [stop,free] with [hp,hu,hl,hi,hj,e]
  · exact (layout_cell blockDigits _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans
      (coef_high_zero (le_trans Common.one_le_two hp) hu (outside_block _ _ _ _ _ _ stop))
  exact lt_irrefl _ _ (lt_of_lt_of_le (strict_grade hi hj (strict_of_ne free)) e)

theorem block_increasing (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p (upper r k*s))) :
    Γ ⊢[PRAAx] increasing grade p (dimension r k) s (pairT r k) (block p r k s u) := by
  dsimp only [increasing]
  ipra_enter [] with [hp,hu] using [subst_dimension,subst_upper,subst_block]
  ipra_enter [] with [hp,hu] using [subst_dimension,subst_upper,subst_block]
  ipra_enter [hl,hi,hj,e] with [hp,hu] using [subst_dimension,subst_upper,subst_block]
  exact block_increasing_at hp hu hl hi hj e

private theorem edge_step (r i j : PTm n) :
    Γ ⊢[PRAAx] (edge r i j ≐ zero) ⋎ (chainLevel r i ≐ succ (chainLevel r j)) := by
  unfold edge
  ipra_cases (lt_or_le j (r+r)) as [low,high]
  · ipra_rw [cut_before _ _ low]
    ipra_cases (eq_or_ne (succ j) i) as [hit,miss] with [low]
    · refine .orI₂ ?_
      have a := Order.succ_le_succ low
      unfold chainLevel
      ipra_rw [← hit,cut_before _ _ a,cut_before _ _ (le_of_lt a)] using [SpreadKrylov.subst_cut]
    exact .orI₁ (eqb_of_ne miss)
  exact .orI₁ (cut_after _ _ high)

theorem chain_backStep (r k s : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] backStep grade p (dimension r k) s (pairT r k) (chainForm p r k s) := by
  dsimp only [backStep]
  ipra_enter [] with [hp] using [subst_dimension,subst_chainForm]
  ipra_enter [] with [hp] using [subst_dimension,subst_chainForm]
  ipra_enter [hl,hi,hj] with [hp] using [subst_dimension,subst_chainForm]
  ipra_rw [chain_value _ _ _ _ _ _ _ hp hl hi hj,grade_at,grade_at]
  exact edge_step _ _ _

#print axioms strict_grade
#print axioms block_increasing
#print axioms chain_backStep

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
