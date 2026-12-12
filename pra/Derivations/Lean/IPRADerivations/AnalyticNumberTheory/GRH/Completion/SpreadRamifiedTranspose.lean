import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedArray

/-! Squared norm after one transposed difference step. Both sides
are sums over the decoded signed vector. The order of the output
indices is exchanged by finite Fubini before applying the fibre bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedArray

open_ipra
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum flatB flat_at flatten)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)
open SpreadRamifiedDifference (column square square_at energy lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def norm (d x : PTm n) := energy unpack d x
ipra_subst norm [SpreadRamifiedDifference.subst_energy]

theorem packed_square (a : ZB) (K z x k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ z*K)) :
    Γ ⊢[PRAAx] inst2 (square unpack) k (build a K z x) ≐
      inst2 (flatB (cell (square a))) k (pairT K (pairT z x)) := by
  refine .eqTrans ?_ (flat_at _ _ _ _).eqSymm
  rw [cell_at,square_at,square_at]
  have h := zabs_congr (unpack_at _ _ _ _ _ (decode a K z x k hk))
  exact congrMul h h

theorem transpose (a : ZB) (K z x : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] norm (succ z*K) (build a K z x) ≐
      ap2 (sumF (pB (cell (square a)))) K (pairT (succ z) (pairT z x)) := by
  refine .eqTrans ?_ (fubini _ _ _ _)
  refine .eqTrans ?_ (flatten _ (Common.pos_of_one_le hK))
  apply sum_congr_bounded
  ipra_enter [hk]
  exact packed_square a _ _ _ _ hk

theorem before (z j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (blkB (square unpack)) j (pairT z x) ≐
      energy row z (pairT (j*z) x) := by
  refine (blk_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_offB,square_at,square_at]
  simp only [row,ZB.val,inst2_offB]
  exact .eqRefl _

theorem after (a : ZB) (z j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (cell (square a))) j (pairT (succ z) (pairT z x)) ≐
      energy a (succ z) (pairT z (pairT (j*z) x)) := by
  refine (pB_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_colB,cell_at]
  unfold line
  ipra_rw* [fst_pair,snd_pair]

theorem step (K z x : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (norm (K*z) x)
      (succ z*(succ z*norm (succ z*K) (transform K z x))) := by
  have out := transpose (column row) K z x hK
  refine le_congr (block_sum _ _ _ _).eqSymm
    (congrMul (.eqRefl _) (congrMul (.eqRefl _) out.eqSymm)) ?_
  ipra_sum_lin on K [hj]
  ipra_scope j sh Δ shifting [z,x]
  ipra_rw [before,after]
  exact lower row z' (pairT (j*z') x')

#print axioms transpose
#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedArray
