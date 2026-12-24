import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.EvalTactics

/-! # Regroup a rectangular slab into coordinate lines

The address (a+j)D+l has stride D in the free coordinate j.
Regroup consecutive blocks, then use finite Fubini so that j
runs in the inner sum. This also applies to empty slabs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CoordinateLines

open_ipra
open LeanProofs.IPRA.BlockSum (blkB blk_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cells (F : PTm 2) : PTm 3 :=
  inst2 F ((fstT (var 2) + var 0) * fstT (sndT (var 2)) + var 1) (sndT (sndT (var 2)))

theorem cells_at (F : PTm 2) (j l a D y : PTm n) :
    Γ ⊢[PRAAx] inst3 (cells F) j l (pairT a (pairT D y)) ≐ inst2 F ((a+j)*D+l) y := by
  ipra_eval! [cells,subst_inst2]

theorem line_at (F : PTm 2) (j l a D y : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (cells F)) j (pairT l (pairT a (pairT D y))) ≐
      inst2 F ((a+j)*D+l) y :=
  (Fubini.col_pt _ _ _ _).eqTrans (cells_at _ _ _ _ _ _)

theorem row_sum (F : PTm 2) (j a D y : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (blkB F)) j (pairT a (pairT D y)) ≐
      inst2 (oB (cells F)) j (pairT D (pairT a (pairT D y))) := by
  refine (inst2_offB_pair _ _ _ _).eqTrans ((blk_at _ _ _ _).eqTrans
    (.eqTrans ?_ (oB_at _ _ _ _).eqSymm))
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  simp only [Syn.shift,subst_pairT,PTm.subst_mul,PTm.subst_add]
  exact (inst2_offB_pair _ _ _ _).eqTrans
    ((Fubini.row_pt _ _ _ _).eqTrans (cells_at _ _ _ _ _ _)).eqSymm

theorem slab_sum (F : PTm 2) (a L D y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (blkB F))) L (pairT a (pairT D y)) ≐
      ap2 (sumF (pB (cells F))) D (pairT L (pairT a (pairT D y))) := by
  refine .eqTrans ?_ (fubini _ _ _ _)
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  simp only [Syn.shift,subst_pairT]
  exact row_sum _ _ _ _ _

#print axioms cells_at
#print axioms line_at
#print axioms row_sum
#print axioms slab_sum

end LeanProofs.IPRA.Analysis.CoordinateLines
