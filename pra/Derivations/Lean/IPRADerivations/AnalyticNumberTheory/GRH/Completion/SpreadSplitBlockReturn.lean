import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBlockAddresses

/-! A low support address returns its original place and
coordinate. The excluded entries are not subject to the
inverse law. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_return (r k s l i j : PTm n)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    Γ ⊢[PRAAx] returnsAt blockDigits blockReader (upper r k*s) (blockParams r k s) l i j := by
  dsimp only [returnsAt]
  ipra_rw [block_digit] using [subst_inst2]
  ipra_enter [low] with [hl,hj]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hl)
  have e := BlockSum.qr_block (i := blockIndex r k i j) pos hl
  have small := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) low)
  have localIndex := lt_congr e.andE₁ (.eqRefl _) small
  refine (block_reader _ _ _ _).eqTrans (congrPairT e.andE₂ ?_)
  ipra_rw [e.andE₁] using [subst_blockEntry]
  exact read_block_index _ _ _ _ hj localIndex

theorem block_returns (r k s : PTm n) :
    Γ ⊢[PRAAx] returnsEntries blockDigits blockReader (dimension r k) s (upper r k*s) (blockParams r k s) := by
  unfold returnsEntries returnsPlace returnsColumn
  ipra_enter [hl,hj,hi] using [subst_upper,subst_dimension,subst_blockParams,subst_returnsAt]
  exact block_return _ _ _ _ _ _ hl hj

#print axioms block_return
#print axioms block_returns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
