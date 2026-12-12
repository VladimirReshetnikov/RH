import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPivotPrefix
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound
import IPRADerivations.Foundations.BoundedInductTactic

/-! Prefix invariance for the literal Gaussian elimination loop. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotHistory

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalEliminationLoop (matrix history matrix_zero history_zero matrix_succ history_succ
  history_previous subst_matrix subst_history)
open GaussianRationalPivotHistoryCount (count count_congr count_congr_bounded subst_count)
open GaussianRationalRankNullityCriterion (rank finalHistory)
open GaussianRationalMonicReduction (subst_singleton)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_append)
open SpreadPivotPrefix (samePrefix subst_samePrefix advance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agree (A B R M N k : PTm n) : Fm PTm n :=
  (history A R M k ≐ history B R N k) ⋏
    samePrefix (matrix A R M k) (matrix B R N k) R M

ipra_subst agree

theorem step (A B R M N k : PTm n)
    (fit : Γ ⊢[PRAAx] le M N) (hk : Γ ⊢[PRAAx] lt k M)
    (ih : Γ ⊢[PRAAx] agree A B R M N k) :
    Γ ⊢[PRAAx] agree A B R M N (succ k) := by
  have pair := advance _ _ _ _ _ _ _ _ fit ih.andE₂ ih.andE₁ hk
  unfold agree
  ipra_rw [matrix_succ A,matrix_succ B,history_succ A,history_succ B]
    using [subst_samePrefix]
  refine .andI ?_ pair.andE₂
  ipra_rw [pair.andE₁,ih.andE₁] using [subst_append,subst_singleton]

theorem stages (A B R M N k : PTm n)
    (fit : Γ ⊢[PRAAx] le M N) (hk : Γ ⊢[PRAAx] le k M)
    (cells : Γ ⊢[PRAAx] samePrefix A B R M) :
    Γ ⊢[PRAAx] agree A B R M N k := by
  ipra_binduct_upto k using [subst_agree]
  · unfold agree
    ipra_rw [matrix_zero A,matrix_zero B,history_zero A,history_zero B] using [subst_samePrefix]
    exact .andI (.eqRefl _) cells
  · ipra_step [ih,hi] with [fit,hk] using [subst_agree]
    exact step _ _ _ _ _ _ fit (lt_of_lt_of_le hi hk) ih

theorem count_suffix (A R M N s : PTm n) :
    Γ ⊢[PRAAx] count (history A R N (M+s)) M ≐ count (history A R N M) M := by
  ipra_induct s using [subst_count,subst_history]
  · ipra_rw [add_zero M] using [subst_count,subst_history]
  · ipra_step [ih] using [subst_count,subst_history]
    ipra_rw [add_succ] using [subst_count,subst_history]
    refine Prf.eqTrans ?_ ih
    apply count_congr_bounded
    ipra_enter [hi] using [subst_history]
    exact history_previous _ _ _ _ _ (lt_of_lt_of_le hi (le_add_right _ _))

theorem initial_rank (A B R M s : PTm n)
    (cells : Γ ⊢[PRAAx] samePrefix A B R M) :
    Γ ⊢[PRAAx] count (finalHistory B R (M+s)) M ≐ rank A R M := by
  have h := stages A B R M (M+s) M (le_add_right _ _) (le_refl _) cells
  exact (count_suffix B R M (M+s) s).eqTrans (count_congr h.andE₁.eqSymm (.eqRefl _))

#print axioms initial_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPivotHistory
