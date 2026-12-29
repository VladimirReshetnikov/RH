import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCountFactors
import IPRADerivations.Core.BlockSum

/-! # Grouping natural count rows in equal blocks

The flat row at index i H + a and row a of block i use the same
data. Thus summing k H rows at once gives the same result as a
matrix sum over the k individual totals. Both indices may range
over empty sets. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat_at matAdd_at)
open RationalDivision (rationalEq_of_eq rationalEq_add_congr rationalEq_symm rationalEq_trans)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalRowSampling (ones subst_ones)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A V f g d d' y : PTm 2}
  {i j k H r M x z w u E F W T N : PTm n}

theorem matSum_natural_entry (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      rationalEq (cell (inst2 A (var 0) (Syn.shift x)) (Syn.shift i) (Syn.shift j))
        (natCode (inst2 g (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] rationalEq (cell (matSum A k x M) i j) (natCode (ap2 (sumF g) k w)) := by
  ipra_induct_upto k (trivial) using [subst_rationalEq,subst_cell,subst_matSum,subst_natCode,subst_ap2]
  · refine rationalEq_trans (matEq_at (matSum_zero A x M) hi hj) (rationalEq_of_eq ?_)
    exact (zeroMat_at _ _ _ _ hi hj).eqTrans (natCode_congr (sum_zero g w).eqSymm)
  · ipra_step [ih,ha] with [hi,hj] using [subst_rationalEq,subst_cell,subst_matSum,subst_natCode,subst_ap2]
    exact ipra_chain rationalEq_trans [
      matEq_at (matSum_succ A _ _ _) hi hj,
      rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hj),
      rationalEq_add_congr ih (h.allOpen.wk2.impE ha),
      rationalEq_of_eq ((natCode_add _ _).eqTrans (natCode_congr (sum_succ' _ _ _).eqSymm))]

def countBlock (d d' : PTm 2) (i H u w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    inst2 d' (Syn.shift i*Syn.shift H+var 0) (Syn.shift w) ≐ inst2 d (var 0) (Syn.shift u))

def countBlocks (d d' y : PTm 2) (k H z w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    countBlock d d' (var 0) (Syn.shift H) (inst2 y (var 0) (Syn.shift z)) (Syn.shift w))

def blockTotals (A f d y : PTm 2) (k H r x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let p := inst2 y (var 0) (Syn.shift z)
    let h := Syn.shift H
    let b := Syn.shift r
    matEq (inst2 A (var 0) (Syn.shift x))
      (matMul (ones h) (naturalRows f d h b p) one h b) one b)

ipra_subst countBlock [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst countBlocks [Syn.shift_subst,Syn.subst_shift,subst_countBlock,subst_inst2]
ipra_subst blockTotals [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_ones,subst_matEq,
  subst_matMul,subst_naturalRows]

theorem countBlock.entry (f : PTm 2) (h : Γ ⊢[PRAAx] countBlock d d' i H u w)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (matMul (ones H) (naturalRows f d H r u) one H r) zero j ≐
      natCode (inst2 (blkB (naturalRowsColumn f d')) i (pairT H (pairT j w))) := by
  refine (ones_naturalRows_at f d H u hj).eqTrans (natCode_congr ?_)
  refine Prf.eqTrans ?_ (blk_at _ _ _ _).eqSymm
  apply sum_congr_bounded
  ipra_enter [ha] using [subst_inst2,subst_pairT]
  refine (naturalRowsColumn_at f d _ _ _).eqTrans (Prf.eqTrans ?_ (inst2_offB_pair _ _ _ _).eqSymm)
  exact (congrInst2 f (.eqRefl _) (h.allOpen.wk.impE ha).eqSymm).eqTrans
    (naturalRowsColumn_at f d' _ _ _).eqSymm

private theorem total_entry (blocks : Γ ⊢[PRAAx] countBlocks d d' y k H z w)
    (rows : Γ ⊢[PRAAx] blockTotals A f d y k H r x z) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell (matSum A k x (one+r)) zero j)
      (natCode (ap2 (sumF (blkB (naturalRowsColumn f d'))) k (pairT H (pairT j w)))) := by
  refine matSum_natural_entry (le_add_right one _) (lt_of_lt_of_le hj (le_add_left _ one)) ?_
  ipra_enter [ha] with [hj] using [subst_rationalEq,subst_cell,subst_inst2,subst_natCode,subst_pairT]
  have block := blocks.allOpen.wk.impE ha
  have row := rows.allOpen.wk.impE ha
  exact rationalEq_trans (matEq_at row (zero_lt_succ zero) hj)
    (rationalEq_of_eq (countBlock.entry f block hj))

theorem countBlocks.total (blocks : Γ ⊢[PRAAx] countBlocks d d' y k H z w)
    (rows : Γ ⊢[PRAAx] blockTotals A f d y k H r x z) :
    Γ ⊢[PRAAx] matEq (matMul (ones (k*H)) (naturalRows f d' (k*H) r w) one (k*H) r)
      (matSum A k x (one+r)) one r := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [blocks,rows] using [subst_countBlocks,subst_blockTotals,subst_rationalEq,
    subst_cell,subst_matMul,subst_ones,subst_naturalRows,subst_matSum]
  ipra_rw [Order.eq_zero_of_lt_one hi] using [subst_rationalEq,subst_cell]
  refine rationalEq_trans (rationalEq_of_eq ((ones_naturalRows_at f d' _ _ hj).eqTrans
    (natCode_congr (block_sum _ _ _ _)))) (rationalEq_symm ?_)
  exact total_entry blocks rows hj

theorem normalizedFactors.total
    (h : Γ ⊢[PRAAx] normalizedFactors A V f d y F W T k x u z H r N)
    (blocks : Γ ⊢[PRAAx] countBlocks d d' y k H z w)
    (flat : Γ ⊢[PRAAx] matEq E
      (matMul (ones (k*H)) (naturalRows f d' (k*H) r w) one (k*H) r) one r) :
    Γ ⊢[PRAAx] matEq E (matSum A k x (one+r)) one r := by
  refine matEq_trans flat (countBlocks.total blocks ?_)
  unfold blockTotals
  ipra_enter [hi]
  exact (h.allOpen.wk.impE hi).andE₁

#print axioms matSum_natural_entry
#print axioms countBlock.entry
#print axioms countBlocks.total
#print axioms normalizedFactors.total

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
