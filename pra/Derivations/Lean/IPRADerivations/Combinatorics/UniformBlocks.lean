import IPRADerivations.Combinatorics.FiberTranslations
import IPRADerivations.Core.BlockSum

/-! # One distinguished block and a family of equinumerous blocks

Append a digit in radix Q at the high end of a word of range N.
The zero digit has weight f. For each positive digit, a permutation
on the original range identifies the corresponding block with g.
This gives the exact total over the enlarged range. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra exports
open LeanProofs.IPRA.BlockSum (block_sum blkB blk_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N Q x y z w a : PTm n} {f g h p q : PTm 2}

def firstBlock (f h : PTm 2) (N x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 h (var 0) (Syn.shift z) ≐ inst2 f (var 0) (Syn.shift x))

def otherBlocks (g h p q : PTm 2) (N Q y z w : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift Q) ⟶
    identifies g (offB h) p q (Syn.shift N) (Syn.shift y)
      (pairT (var 0 * Syn.shift N) (Syn.shift z)) (pairT (var 0) (Syn.shift w)))

ipra_subst firstBlock [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst otherBlocks [Syn.shift_subst,Syn.subst_shift,subst_identifies]

theorem otherBlocks_at (b : Γ ⊢[PRAAx] otherBlocks g h p q N Q y z w)
    (ha : Γ ⊢[PRAAx] le one a) (ht : Γ ⊢[PRAAx] lt a Q) :
    Γ ⊢[PRAAx] identifies g (offB h) p q N y (pairT (a*N) z) (pairT a w) := by
  unfold otherBlocks at b
  ipra_elim b at a with [ha,ht] using [subst_identifies]

theorem first_sum (b : Γ ⊢[PRAAx] firstBlock f h N x z) :
    Γ ⊢[PRAAx] ap2 (sumF (blkB h)) one (pairT N z) ≐ ap2 (sumF f) N x := by
  refine (sum_singleton _ _).eqTrans ((blk_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_))
  unfold firstBlock at b
  ipra_enter [hi]
  refine (inst2_offB_pair _ _ _ _).eqTrans ?_
  exact (congrInst2 h ((congrAdd (zero_mul _) (.eqRefl _)).eqTrans (zero_add _))
    (.eqRefl _)).eqTrans (b.allOpen.wk.impE hi)

theorem other_sum (hq : Γ ⊢[PRAAx] le one Q) (b : Γ ⊢[PRAAx] otherBlocks g h p q N Q y z w) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (blkB h))) (monus Q one) (pairT one (pairT N z)) ≐
      monus Q one * ap2 (sumF g) N y := by
  refine SumTactics.sum_const_of _ _ _ _ ?_
  ipra_enter [hi] with [hq,b] using [subst_otherBlocks]
  have a := le_congr (add_succ one _) (eq_add_of_le hq).eqSymm (add_le_add_left one hi)
  have e := otherBlocks_at b (le_add_right one _) a
  exact (inst2_offB_pair _ _ _ _).eqTrans ((blk_at _ _ _ _).eqTrans (identifies_sum e).eqSymm)

theorem uniform_blocks (hq : Γ ⊢[PRAAx] le one Q) (b : Γ ⊢[PRAAx] firstBlock f h N x z)
    (c : Γ ⊢[PRAAx] otherBlocks g h p q N Q y z w) :
    Γ ⊢[PRAAx] ap2 (sumF h) (N*Q) z ≐
      ap2 (sumF f) N x + monus Q one * ap2 (sumF g) N y := by
  refine (congrAp2 _ (mul_comm _ _) (.eqRefl _)).eqTrans ((block_sum h Q N z).eqTrans ?_)
  exact (congrAp2 _ (eq_add_of_le hq) (.eqRefl _)).eqTrans
    ((sum_split _ _ _ _).eqTrans (congrAdd (first_sum b) (other_sum hq c)))

#print axioms uniform_blocks

end LeanProofs.IPRA.Combinatorics.FiniteRetraction
