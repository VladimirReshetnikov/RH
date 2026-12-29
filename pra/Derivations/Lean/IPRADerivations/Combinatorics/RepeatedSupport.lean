import IPRADerivations.Combinatorics.FiniteBijection
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.PairedData
import IPRADerivations.Core.SumTactics

/-! # Support counts on repeated blocks

Index s copies of a support by the interval of length s * N. The
remainder modulo N gives the original index. Pairing the data lets
two such supports share a parameter for the finite bijection principle. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Combinatorics.RepeatedSupport

open_ipra
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Combinatorics.FiniteBijection (inst2_sgB)
open LeanProofs.IPRA.PairedSum (fstB sndB left_data_at right_data_at)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum qr_block)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def copies (f : PTm 2) : PTm 2 :=
  inst2 f (rem (var 0) (fstT (var 1))) (sndT (var 1))

theorem copies_at (f : PTm 2) (i N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (copies f) i (pairT N x) ≐ inst2 f (rem i N) x := by
  ipra_eval! [copies,subst_inst2,rem]

private theorem copy_block (f : PTm 2) (i x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] inst2 (blkB (sg (copies f))) i (pairT N (pairT N x)) ≐
      ap2 (sumF (sg f)) N x := by
  refine (blk_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj] with [hN]
  refine (inst2_offB_pair _ _ _ _).eqTrans ?_
  rw [inst2_sgB,inst2_sgB]
  have r := (qr_block (i := Syn.shift i) (Common.pos_of_one_le hN) hj).andE₂
  exact Common.congrSg ((copies_at f _ _ _).eqTrans (congrInst2 f r (.eqRefl _)))

theorem copies_sum (f : PTm 2) (s x : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ap2 (sumF (sg (copies f))) (s * N) (pairT N x) ≐
      ap2 (sumF (sg f)) N x * s := by
  refine (block_sum (sg (copies f)) s N (pairT N x)).eqTrans
    ((SumTactics.sum_const_of _ _ _ _ ?_).eqTrans (IPRA.mul_comm s _))
  ipra_enter [_hi] with [hN]
  exact copy_block f _ _ hN

theorem fst_sum (f : PTm 2) (M x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (sg (fstB f))) M (pairT x y) ≐ ap2 (sumF (sg f)) M x := by
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_sgB,inst2_sgB]
  exact Common.congrSg (left_data_at f _ _ _)

theorem snd_sum (f : PTm 2) (M x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (sg (sndB f))) M (pairT x y) ≐ ap2 (sumF (sg f)) M y := by
  apply sum_congr_bounded
  ipra_enter [_hi]
  rw [inst2_sgB,inst2_sgB]
  exact Common.congrSg (right_data_at f _ _ _)

#print axioms copies_at
#print axioms copies_sum
#print axioms fst_sum
#print axioms snd_sum

end LeanProofs.IPRA.Combinatorics.RepeatedSupport
