import IPRADerivations.Foundations.SignedBlocks
import IPRADerivations.Foundations.SignedMatrixProduct
import IPRADerivations.Foundations.SignedTupleSum

/-! # Grouping a signed sum by residue classes

Each contiguous block contributes exactly one term to each progression
a, a+N, … . Exchanging the block and residue indices works for all N
and m, including empty intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.SignedBlocks (blocks blocks_at blocks_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueBody (f : ZB) : ZB :=
  bundle (k := 2) (f.val (var 1 + var 0 * var 2) (var 3))

theorem residueBody_at (f : ZB) (a N x j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((residueBody f).val j (pairT a (pairT N x))) (f.val (a+j*N) x) := by
  have h := bundle_at (Γ := Γ) (k := 2) (f.val (var 1 + var 0 * var 2) (var 3)) j ![a,N,x]
  rw [subst_val,PTm.subst_add,PTm.subst_mul] at h
  exact h

private def blockCell (f : ZB) : ZB :=
  bundle (k := 2) (f.val (var 1 * var 2 + var 0) (var 3))

private theorem blockCell_at (f : ZB) (j N x a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((blockCell f).val a (pairT j (pairT N x))) (f.val (j*N+a) x) := by
  have h := bundle_at (Γ := Γ) (k := 2) (f.val (var 1 * var 2 + var 0) (var 3)) a ![j,N,x]
  rw [subst_val,PTm.subst_add,PTm.subst_mul] at h
  exact h

private theorem block_row (f : ZB) (j N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((blocks f).val j (pairT N x))
      ((blockCell f).sum N (pairT j (pairT N x))) := by
  apply ZT.derive
  rw [ZT.toZ_eq (blocks_at _ _ _ _)]
  refine toZ_sum_congr _ _ _ _ _ ?_
  ipra_enter [_ha] using [subst_pairT]
  apply ZT.derive
  rw [ZT.toZ_eq (offZB_val _ _ _ _),ZT.toZ_eq (blockCell_at _ _ _ _ _)]

theorem regroup_residues (f g : ZB) (N m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (g.val (var 0) (Syn.shift y))
        ((residueBody f).sum (Syn.shift m) (pairT (var 0) (pairT (Syn.shift N) (Syn.shift x)))))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (N*m) x) (g.sum N y) := by
  apply ZT.derive
  rw [toZ_sum_bound_congr _ (mul_comm N m),ZT.toZ_eq (blocks_sum _ _ _ _)]
  refine ZT.toZ_eq (sum_exchange (blocks f) (blockCell f) g (residueBody f) m N
    (pairT N x) (pairT N x) y (pairT N x) ?_ ?_ ?_)
  · ipra_enter [_hj] using [subst_pairT]
    exact block_row f _ _ _
  · rw [shift_pairT]
    exact h
  · ipra_enter [_hj,_ha] using [subst_pairT]
    apply ZT.derive
    rw [ZT.toZ_eq (blockCell_at _ _ _ _ _),ZT.toZ_eq (residueBody_at _ _ _ _ _)]
    exact toZ_val_congr f (add_comm _ _) (.eqRefl _)

#print axioms residueBody_at
#print axioms regroup_residues

end LeanProofs.IPRA.ZB
