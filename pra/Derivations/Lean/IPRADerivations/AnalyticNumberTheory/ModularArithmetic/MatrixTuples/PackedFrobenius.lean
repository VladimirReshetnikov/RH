import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueDot
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # The Frobenius pairing in packed coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.BlockSum (blk_at block_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d X Y i j : PTm n}

def frobenius (p m d X Y : PTm n) := rem (ResiduePivot.dot p (d*m) X Y) p

def pairData (p m X Y : PTm n) := pairT (pairT p m) (pairT X Y)

def pairTerm : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  entry (fstT a) (sndT a) (fstT b) (var 1) (var 0) * entry (fstT a) (sndT a) (sndT b) (var 1) (var 0)

ipra_subst frobenius [rem,ResiduePivot.subst_dot]
ipra_subst pairData

theorem frobenius_symm (p m d X Y : PTm n) :
    Γ ⊢[PRAAx] frobenius p m d X Y ≐ frobenius p m d Y X :=
  congrAp2 remF (ResiduePivot.dot_comm _ _ _ _) (.eqRefl _)

theorem pairTerm_at (p m X Y i j : PTm n) :
    Γ ⊢[PRAAx] inst3 pairTerm j i (pairData p m X Y) ≐ entry p m X i j * entry p m Y i j := by
  ipra_eval [pairTerm,pairData,subst_entry]

theorem pair_rows (p m d X Y : PTm n) :
    Γ ⊢[PRAAx] ResiduePivot.dot p (d*m) X Y ≐ ap2 (sumF (oB pairTerm)) d (pairT m (pairData p m X Y)) := by
  unfold ResiduePivot.dot
  refine (block_sum _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hj] using [subst_pairData]
  refine (blk_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairData]
  rw [inst2_rowB]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((ResiduePivot.product_at _ _ _ _).eqTrans ?_)
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact (pairTerm_at _ _ _ _ _ _).eqSymm

theorem pair_columns (p m d X Y : PTm n) :
    Γ ⊢[PRAAx] ResiduePivot.dot p (d*m) X Y ≐ ap2 (sumF (pB pairTerm)) m (pairT d (pairData p m X Y)) :=
  (pair_rows _ _ _ _ _).eqTrans (fubini _ _ _ _)

#print axioms frobenius_symm
#print axioms pair_rows
#print axioms pair_columns

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
