import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceColumns
import IPRADerivations.Core.SumOrder

/-! # Bounds for the column and box offsets of a stage

If the last level, stage index and gap parameter are bounded by N, the
sum of previous levels is at most N². This gives simultaneous bounds
N³ for the column offset and N⁴ for the box offset, also at stage zero. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m h j g N : PTm n}

theorem levelSum_le_square (rank : Γ ⊢[PRAAx] le (level m h j) N)
    (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] le (levelSum m h j) (N*N) := by
  refine le_trans ?_ (mul_le_mul_right N hj)
  apply sum_le_uniform_bound levels
  ipra_enter [hi] with [rank] using [subst_level]
  ipra_rw [levels_at]
  refine le_trans ?_ rank
  exact add_le_add_left _ (mul_le_mul_right _ (Common.succ_le_succ (le_of_lt hi)))

theorem stage_offsets (rank : Γ ⊢[PRAAx] le (level m h j) N)
    (hj : Γ ⊢[PRAAx] le j N) (hg : Γ ⊢[PRAAx] le g N)
    (hN : Γ ⊢[PRAAx] le (num 3) N) :
    Γ ⊢[PRAAx] le (columnOffset m h j g) (N*N*N) ⋏ le (boxOffset m h j g) (N*N*N*N) := by
  have hm := le_trans (le_add_right m (succ j*h)) rank
  have hs := levelSum_le_square rank hj
  have a := Common.monus_le_self (Γ := Γ) (succ two*g) (baseShift m h)
  have b := Common.monus_le_self (Γ := Γ) (two*g) h
  refine .andI ?_ ?_
  · ipra_le [columnOffset,baseOffset,extra] sl a + 𝔞 j*sl b + 𝔞 (succ two+two*j)*sl hg +
      𝔞 (two*N)*sl hj + 𝔞 (N*(N+one))*sl hN
  ipra_le [boxOffset,baseOffset,extra] 𝔞 m*sl a + 𝔞 (levelSum m h j)*sl b +
    𝔞 (succ two*m+two*levelSum m h j)*sl hg + 𝔞 (succ two*N)*sl hm +
    𝔞 (two*N)*sl hs + 𝔞 (N*N*(N+one))*sl hN

#print axioms levelSum_le_square
#print axioms stage_offsets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage
