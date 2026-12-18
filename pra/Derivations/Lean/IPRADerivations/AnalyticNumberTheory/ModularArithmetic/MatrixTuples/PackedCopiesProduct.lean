import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDiagonalCopies

/-! # A direct sum acts separately on the corresponding row blocks -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.BlockSum (block_sum blk_at)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r l i j k : PTm n}

theorem dot_copies (B A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] lt l r) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] dot p (d*r) (d*r) (copies p d r B) A (l*d+i) j ≐
      dot p d d B (rowBlock p d r k A l) i j := by
  unfold dot
  refine (congrAp2 _ (IPRA.mul_comm _ _) (.eqRefl _)).eqTrans
    ((block_sum _ _ _ _).eqTrans ((sum_supported_at _ hl ?_).eqTrans ?_))
  · ipra_enter [hs,ne] with [hp,hd,hl,hi] using [subst_args,subst_copies]
    refine (blk_at _ _ _ _).eqTrans (sum_zero_of_bounded _ _ _ ?_)
    ipra_enter [ha] with [hp,hd,hl,hi,hs,ne] using [subst_args,subst_copies]
    exact (inst2_offB_pair _ _ _ _).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans
      (mul_eq_zero_of_left (copies_other _ hp hd hl hs ne hi ha)))
  refine (blk_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [ha] with [hp,hd,hl,hi,hj] using [subst_args,subst_copies,subst_rowBlock]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (factor_at _ _ _ _ _ _ _ _).eqSymm))
  exact congrMul (copies_same _ hp hd hl hi ha) (rowBlock_entry _ hp hl ha hj).eqSymm

theorem rowBlock_copies_mul (k B A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] rowBlock p d r k (mul p (d*r) (d*r) k (copies p d r B) A) l ≐
      mul p d d k B (rowBlock p d r k A l) := by
  refine ext hp (rowBlock_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hd,hl] using [subst_entry,subst_rowBlock,subst_mul,subst_copies]
  exact (rowBlock_entry _ hp hl hi hj).eqTrans ((mul_at _ _ _ hp (block_lt hl hi) hj).eqTrans
    ((congrAp2 remF (dot_copies _ _ hp hd hl hi hj) (.eqRefl _)).eqTrans
      (mul_at _ _ _ hp hi hj).eqSymm))

#print axioms dot_copies
#print axioms rowBlock_copies_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
