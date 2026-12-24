import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridCounts
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueWordSum

/-! # Exact partition of a box by residue grids

Group the paired words first by coarse word, then exchange the
two sums. Each inner sum in the new order is a grid count. No
variation bound or other condition on the summand is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open WordZip (params subst_params mapped mapped_pair rowData)
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L q d r : PTm n}

def paired (F : PTm 2) : PTm 3 := inst2 (reader F) (var 0) (pairT (var 1) (var 2))

theorem paired_at (F : PTm 2) (w r z : PTm n) :
    inst3 (paired F) w r z = inst2 (reader F) w (pairT r z) := by
  unfold paired
  rw [inst3,subst_inst2,subst_pairT]
  rfl

theorem pair_at (F : PTm 2) (L w y : PTm n) (hr : Γ ⊢[PRAAx] lt r (pw q d)) :
    Γ ⊢[PRAAx] inst2 (offB (mapped F)) r (rowData L q d w y) ≐
      inst2 (rowB (paired F)) r (pairT w (pairT (params L q d) y)) := by
  refine (mapped_pair _ _ _ _ hr).eqTrans (.eqTrans ?_ (Fubini.row_pt _ _ _ _).eqSymm)
  rw [paired_at]
  exact (reader_at _ _ _ _ _ _ _).eqSymm

theorem coarse_at (F : PTm 2) (L q d w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (blkB (mapped F)) w (pairT (pw q d) (pairT (params L q d) y)) ≐
      inst2 (oB (paired F)) w (pairT (pw q d) (pairT (params L q d) y)) := by
  refine (blk_at _ _ _ _).eqTrans (.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  simp only [Syn.shift,subst_pairT,PTm.subst_mul,pw,subst_ap2,subst_params]
  exact pair_at _ _ _ _ .hyp0

def grids (F : PTm 2) := pB (paired F)

def gridData (L q d y : PTm n) := pairT (pw L d) (pairT (params L q d) y)

theorem grid_at (F : PTm 2) (L q d r y : PTm n) :
    Γ ⊢[PRAAx] inst2 (grids F) r (gridData L q d y) ≐ count F L q d r y := by
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ (.allImpI ?_))
  simp only [Syn.shift,subst_pairT]
  refine (Fubini.col_pt _ _ _ _).eqTrans ?_
  rw [paired_at]
  exact .eqRefl _

theorem partition_sum (F : PTm 2) (d y : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] ap2 (sumF F) (pw (L*q) d) y ≐ ap2 (sumF (grids F)) (pw q d) (gridData L q d y) := by
  refine (word_sum F d y hL hq).eqTrans ((block_sum _ _ _ _).eqTrans
    (.eqTrans ?_ (fubini (paired F) (pw L d) (pw q d) (pairT (params L q d) y))))
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  simp only [Syn.shift,subst_pairT,pw,subst_ap2,subst_params]
  exact coarse_at _ _ _ _ _ _

#print axioms pair_at
#print axioms coarse_at
#print axioms grid_at
#print axioms partition_sum

end LeanProofs.IPRA.Analysis.ResidueGrid
