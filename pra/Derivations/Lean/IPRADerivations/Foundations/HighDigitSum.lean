import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumLemmas

/-! # Summing over the most significant digit first

Partition the interval of length W·V by its remainder modulo W.
For a fixed remainder t the indices are precisely t + v·W for v < V.
The identity also holds at zero widths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.HighDigitSum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def terms (f : PTm 2) : PTm 3 :=
  inst2 f (var 1 + var 0 * fstT (var 2)) (sndT (var 2))

theorem terms_at (f : PTm 2) (v t W x : PTm n) :
    Γ ⊢[PRAAx] inst3 (terms f) v t (pairT W x) ≐ inst2 f (t + v * W) x := by
  ipra_eval [terms,subst_inst2]
  exact congrInst2 f (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (fst_pair _ _))) (snd_pair _ _)

theorem high_at (f : PTm 2) (v t W x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (terms f)) v (pairT t (pairT W x)) ≐ inst2 f (t + v * W) x := by
  rw [inst2_colB]
  exact (congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (terms_at _ _ _ _ _)

theorem high_sum (f : PTm 2) (W V x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF f) (W * V) x ≐
      ap2 (sumF (pB (terms f))) W (pairT V (pairT W x)) := by
  refine (congrAp2 (sumF f) (mul_comm _ _) (.eqRefl _)).eqTrans
    ((BlockSum.block_sum f V W x).eqTrans (Prf.eqTrans ?_ (fubini (terms f) V W (pairT W x))))
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hv]
  refine (BlockSum.blk_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht]
  rw [inst2_rowB]
  exact (inst2_offB_pair _ _ _ _).eqTrans ((congrInst2 _ (add_comm _ _) (.eqRefl _)).eqTrans
    ((congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (terms_at _ _ _ _ _)).eqSymm)

#print axioms high_sum

end LeanProofs.IPRA.Foundations.HighDigitSum
