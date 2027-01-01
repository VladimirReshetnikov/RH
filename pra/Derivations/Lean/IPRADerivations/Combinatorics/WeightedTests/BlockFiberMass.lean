import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers
import IPRADerivations.Core.BlockSum

/-! # The mass assigned to one consecutive block

A quotient tag recovers the block number. Summing the weights in its
fiber agrees with summing the original weights on that block, including
the case when every block is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum qr_block)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M W j i : PTm n}

def quotient : PTm 2 := quo (var 0) (var 1)

theorem quotient_at (i W : PTm n) : inst2 quotient i W = quo i W := by
  simp [quotient,inst2]

theorem quotient_lt (hi : Γ ⊢[PRAAx] lt i (M*W)) :
    Γ ⊢[PRAAx] lt (inst2 quotient i W) M := by
  rw [quotient_at]
  ipra_cases zero_or_succ W as [zeroW,posW] with [hi]
  · exact lt_zero_absurd _ (lt_congr (.eqRefl _) (mul_eq_zero_of_right zeroW) hi)
  · exact Division.quo_lt_of_lt_mul posW (lt_congr (.eqRefl _) (mul_comm _ _) hi)

theorem quotient_covers (M W : PTm n) : Γ ⊢[PRAAx] covers quotient (M*W) M W := by
  unfold covers
  ipra_enter [hi]
  exact quotient_lt hi

private theorem block_weight (f : PTm 2) (x W j r : PTm n) :
    Γ ⊢[PRAAx] inst2 (blkB (cell quotient f)) r (pairT W (pairT j (pairT W x))) ≐
      inst2 (dB (blkB f)) r (pairT j (pairT W x)) := by
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair,blk_at,blk_at,eqb_comm j r] using [subst_eqb,subst_inst2]
  apply sum_scale_bounded
  ipra_enter [hi] using [subst_eqb]
  ipra_scope t sh Δ shifting [r]
  have q := qr_block (i := r') (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hi)) hi
  ipra_rw [inst2_offB_pair,inst2_offB_pair,cell_at] using [subst_eqb]
  rw [quotient_at]
  ipra_rw [q.andE₁] using [subst_eqb]

theorem mass_block (f : PTm 2) (W x : PTm n) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] mass quotient f (M*W) j W x ≐ ap2 (sumF (offB f)) W (pairT (j*W) x) := by
  refine (block_sum _ _ _ _).eqTrans ((sum_congr_bounded _ _ _ _ _ ?_).eqTrans
    ((sum_delta (blkB f) hj).eqTrans (blk_at _ _ _ _)))
  ipra_enter [_hr]
  exact block_weight _ _ _ _ _

#print axioms quotient_at
#print axioms quotient_lt
#print axioms quotient_covers
#print axioms mass_block

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
