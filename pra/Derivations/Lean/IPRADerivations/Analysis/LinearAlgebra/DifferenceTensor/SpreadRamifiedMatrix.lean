import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedEdge

/-! The two-term coordinate formula also holds for an arbitrary
weighted sum of columns. Prove the identity for each summand first,
then use quantifier-free induction on the length of the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTensor

open_ipra
open SpreadRamifiedArray (unpack transform)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def update (z i : PTm n) (u v : ZT n) := edge z (succ i) u - edge z i v

@[simp] theorem subst_sum {m : ℕ} (σ : Fin n → PTm m) (a : ZB) (N x : PTm n) :
    ZT.subst σ (a.sum N x) = a.sum (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [ZB.sum,ZT.subst,subst_ap2]

ipra_subst update

theorem sum_update (a : ZB) (N u v w z i : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (a.val (var 0) (Syn.shift w)) (update (Syn.shift z) (Syn.shift i)
        (a.val (var 0) (Syn.shift u)) (a.val (var 0) (Syn.shift v))))) :
    Γ ⊢[PRAAx] ZT.eq (a.sum N w) (update z i (a.sum N u) (a.sum N v)) := by
  ipra_induct_upto N (trivial) using [ZT.eq,subst_update,subst_sum]
  · apply ZT.derive
    simp [update,edge,ZB.toZ_sum_zero]
  · ipra_step [ih,hj] using [ZT.eq,subst_update,subst_sum]
    have row := ZT.toZ_eq (h.allOpen.wk2.impE hj)
    have prev := ZT.toZ_eq ih
    apply ZT.derive
    simp only [update,edge,ZT.toZ_sub,ZT.toZ_mul,ZB.toZ_sum_succ,Syn.shift] at row prev ⊢
    rw [prev, row, _root_.sub_add_sub_comm, _root_.mul_add, _root_.mul_add]

theorem term_update (c z f k i j x t : PTm n)
    (hK : Γ ⊢[PRAAx] le one (rows c z f k))
    (hi : Γ ⊢[PRAAx] lt i (succ z)) (hj : Γ ⊢[PRAAx] lt j (rows c z f k)) :
    Γ ⊢[PRAAx] ZT.eq (combination.val t (payload c z f (succ k) (i*rows c z f k+j) x))
      (update z i (combination.val t (payload c z f k (slot z j (succ i)) x))
        (combination.val t (payload c z f k (slot z j i) x))) := by
  apply ZT.derive
  rw [update,edge,edge,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_mul,term_at,term_at,term_at]
  let y := unitVector (c*pw z f) t
  have next := (val_congr unpack (.eqRefl (i*rows c z f k+j)) (advance (Γ := Γ) c z f y k)).trans
    (difference _ _ _ _ _ hK hi hj)
  dsimp only [y] at next
  unfold term
  simp only [ZT.toZ_mul]
  rw [next]
  simp only [edge,ZT.toZ_mul]
  ring_nf

def partialSum (c z f k i x N : PTm n) := combination.sum N (payload c z f k i x)
ipra_subst partialSum

theorem matrix_update (c z f k i j x N : PTm n)
    (hK : Γ ⊢[PRAAx] le one (rows c z f k))
    (hi : Γ ⊢[PRAAx] lt i (succ z)) (hj : Γ ⊢[PRAAx] lt j (rows c z f k)) :
    Γ ⊢[PRAAx] ZT.eq (partialSum c z f (succ k) (i*rows c z f k+j) x N)
      (update z i (partialSum c z f k (slot z j (succ i)) x N)
        (partialSum c z f k (slot z j i) x N)) := by
  unfold partialSum
  apply sum_update
  ipra_enter [_ht] with [hK,hi,hj] using [subst_payload,subst_rows,subst_slot]
  exact term_update _ _ _ _ _ _ _ _ hK hi hj

#print axioms matrix_update

end LeanProofs.IPRA.Analysis.SpreadRamifiedTensor
