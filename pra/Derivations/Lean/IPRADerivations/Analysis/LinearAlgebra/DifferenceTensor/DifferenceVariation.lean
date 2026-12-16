import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedVariation
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedTranspose

/-! # Total variation of a zero-padded difference

The two neighbouring contributions to the absolute difference sum
to at most twice the original mass. Transposing the fibres preserves
this bound regardless of the side lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedDifference

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs_neg zabs_tri)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem variation (a : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] le (total (diff a) N x) (two*total a (succ N) x) := by
  let g := absolute a
  have left : Γ ⊢[PRAAx] le (ap2 (sumF (shiftBody g)) N x) (total a (succ N) x) :=
    le_congr (.eqRefl _) (sum_shift g N x).eqSymm (le_add_left _ _)
  have right : Γ ⊢[PRAAx] le (ap2 (sumF g) N x) (total a (succ N) x) :=
    le_congr (.eqRefl _) (sum_succ' g N x).eqSymm (le_add_right _ _)
  refine le_trans ?_ (le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add left right))
  unfold total
  ipra_sum_lin on N [hi]
  ipra_scope i sh Δ shifting [x]
  unfold g
  rw [absolute_at,absolute_at,absolute_at]
  have e : ZT.toZ Δ ((diff a).val i x') =
      ZT.toZ Δ (a.val (succ i) x') + ZT.toZ Δ (-(a.val i x')) := by
    rw [diff_at,ZT.toZ_neg,sub_eq_add_neg]
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (zabs_neg _)) (zabs_tri e)

theorem column_variation (a : ZB) (z x : PTm n) :
    Γ ⊢[PRAAx] le (total (column a) (succ z) (pairT z x)) (two*total a z x) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (padded_total a z x))
    (variation (pad a) (succ z) (pairT z x))

end LeanProofs.IPRA.Analysis.SpreadRamifiedDifference

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedArray

open_ipra
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum flatB flat_at flatten)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)
open SpreadRamifiedDifference (column absolute absolute_at total column_variation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_absolute (a : ZB) (K z x k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ z*K)) :
    Γ ⊢[PRAAx] inst2 (absolute unpack) k (build a K z x) ≐
      inst2 (flatB (cell (absolute a))) k (pairT K (pairT z x)) := by
  refine .eqTrans ?_ (flat_at _ _ _ _).eqSymm
  rw [cell_at,absolute_at,absolute_at]
  have h := zabs_congr (unpack_at _ _ _ _ _ (decode a K z x k hk))
  exact h

theorem transpose_total (a : ZB) (K z x : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] total unpack (succ z*K) (build a K z x) ≐
      ap2 (sumF (pB (cell (absolute a)))) K (pairT (succ z) (pairT z x)) := by
  refine .eqTrans ?_ (fubini _ _ _ _)
  refine .eqTrans ?_ (flatten _ (Common.pos_of_one_le hK))
  apply sum_congr_bounded
  ipra_enter [hk]
  exact packed_absolute a _ _ _ _ hk

theorem before_total (z j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (blkB (absolute unpack)) j (pairT z x) ≐
      total row z (pairT (j*z) x) := by
  refine (blk_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_offB,absolute_at,absolute_at]
  simp only [row,ZB.val,inst2_offB]
  exact .eqRefl _

theorem after_total (a : ZB) (z j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (cell (absolute a))) j (pairT (succ z) (pairT z x)) ≐
      total a (succ z) (pairT z (pairT (j*z) x)) := by
  refine (pB_at _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_colB,cell_at]
  unfold line
  ipra_rw* [fst_pair,snd_pair]

theorem step_total (K z x : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (total unpack (succ z*K) (transform K z x)) (two*total unpack (K*z) x) := by
  have out := transpose_total (column row) K z x hK
  refine le_congr out.eqSymm (congrMul (.eqRefl _) (block_sum _ _ _ _).eqSymm) ?_
  ipra_sum_lin on K [hj]
  ipra_scope j sh Δ shifting [z,x]
  ipra_rw [before_total,after_total]
  exact column_variation row z' (pairT (j*z') x')

#print axioms step_total

end LeanProofs.IPRA.Analysis.SpreadRamifiedArray
