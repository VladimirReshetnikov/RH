import IPRADerivations.Foundations.SeparableMatrixBound

/-! # Compare two matrices up to a constant on each column -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Foundations.SeparableMatrixBound

open_ipra

variable {k : ℕ} {Γ : List (Fm PTm k)}

def columnCap (f g : PTm 3) (Q x y a K μ : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift Q) ⟶
    le (inst2 (colB f) (var 0) (pairT (Syn.shift a) (Syn.shift x)))
      (Syn.shift K + Syn.shift μ*inst2 (colB g) (var 0) (pairT (Syn.shift a) (Syn.shift y))))

ipra_subst columnCap [Syn.subst_shift,Syn.shift_subst,subst_inst2]

theorem column_cap_sum (f g : PTm 3) (Q x y a K μ : PTm k)
    (bound : Γ ⊢[PRAAx] columnCap f g Q x y a K μ) :
    Γ ⊢[PRAAx] le (inst2 (pB f) a (pairT Q x)) (K*Q + μ*inst2 (pB g) a (pairT Q y)) := by
  ipra_rw [pB_at,pB_at]
  ipra_sum_lin on Q [hs]
  exact bound.allOpen.wk.impE hs

theorem matrix_cap_sum (f g : PTm 3) (v : PTm 2) (Q r x y z K μ : PTm k)
    (bound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      columnCap f g (Syn.shift Q) (Syn.shift x) (Syn.shift y) (var 0)
        (inst2 v (var 0) (Syn.shift z)*Syn.shift K) (Syn.shift μ))) :
    Γ ⊢[PRAAx] le (byColumns f Q r x)
      (ap2 (sumF v) r z*K*Q + μ*byColumns g Q r y) := by
  unfold byColumns
  ipra_sum_lin on r [ha]
  exact column_cap_sum _ _ _ _ _ _ _ _ (bound.allOpen.wk.impE ha)

#print axioms column_cap_sum
#print axioms matrix_cap_sum

end LeanProofs.IPRA.Foundations.SeparableMatrixBound
