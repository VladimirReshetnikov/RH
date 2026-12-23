import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalParts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplice

/-! # Repacking a horizontal pair of matrices

Both blocks are repacked entry by entry. Only the left block
needs a size bound to keep its digits out of the right block. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d N m t A i j : PTm n}

private theorem horizontal_residue (B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (ha : Γ ⊢[PRAAx] lt A (size q d m)) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (entry q d (horizontal q d m A B) i j) p ≐
      entry p d (horizontal p d m (changeBase q p d m A) (changeBase q p d t B)) i j := by
  ipra_cases (lt_or_le j m) as [left,right] with [hq,hp,hn,ha,hi,hj]
  · exact (rem_of_eq (horizontal_left _ _ hq hi left)).eqTrans
      ((changeBase_at _ _ hp hi left).eqSymm.eqTrans (horizontal_left _ _ hp hi left).eqSymm)
  have col := offset_lt hn hj right
  ipra_rw [eq_add_of_le right] using [subst_entry]
  exact (rem_of_eq (horizontal_right _ _ hq ha hi)).eqTrans
    ((changeBase_at _ _ hp hi col).eqSymm.eqTrans
      (horizontal_right _ _ hp (changeBase_lt _ _ _ _ hp) hi).eqSymm)

theorem changeBase_horizontal (B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+t) (ha : Γ ⊢[PRAAx] lt A (size q d m)) :
    Γ ⊢[PRAAx] changeBase q p d N (horizontal q d m A B) ≐
      horizontal p d m (changeBase q p d m A) (changeBase q p d t B) := by
  refine ext hp (changeBase_lt _ _ _ _ hp)
    (horizontal_lt hn (changeBase_lt _ _ _ _ hp) (changeBase_lt _ _ _ _ hp)) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hq,hp,hn,ha] using
    [subst_entry,subst_horizontal,subst_changeBase,subst_size]
  exact (changeBase_at _ _ hp hi hj).eqTrans (horizontal_residue _ hq hp hn ha hi hj)

#print axioms changeBase_horizontal

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
