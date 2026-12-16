import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceTraceDescent

/-! # All line constraints at an intermediate stage

At stage k, exactly k axes have the larger side length. Removing
the outermost one reduces the number of constraints by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTrace

open_ipra
open SpreadRamifiedTensor (tensor rows subst_rows)
open SpreadRamifiedArray (transform)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constraint (c z f k x a : PTm n) :=
  vanishes (succ z) (stride c z f a k) (pw (succ z) (monus k (succ a))) x

def constraints (c z f k x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ constraint (Syn.shift c) (Syn.shift z)
    (Syn.shift f) (Syn.shift k) (Syn.shift x) (var 0))

ipra_subst constraint
ipra_subst constraints [Syn.subst_shift,Syn.shift_subst]

theorem constraint_at {c z f k x a : PTm n}
    (h : Γ ⊢[PRAAx] constraints c z f k x) (ha : Γ ⊢[PRAAx] lt a k) :
    Γ ⊢[PRAAx] constraint c z f k x a := by
  ipra_elim h at a with [ha] using [constraints,subst_constraint]

theorem outermost (c z f k x : PTm n) (h : Γ ⊢[PRAAx] constraints c z f (succ k) x) :
    Γ ⊢[PRAAx] vanishes (succ z) (rows c z f k) one x := by
  have e := constraint_at h (le_refl (succ k))
  unfold constraint at e
  ipra_rw [monus_self,pw_zero] at e using [subst_vanishes]
  exact e

theorem peel_constraint (c z f k x a : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hk : Γ ⊢[PRAAx] lt k f) (ha : Γ ⊢[PRAAx] lt a k)
    (h : Γ ⊢[PRAAx] constraints c z f (succ k) x) :
    Γ ⊢[PRAAx] constraint c z f k (peel (rows c z f k) z x) a := by
  have old := constraint_at h (lt_of_lt_of_le ha (le_of_lt (le_refl (succ k))))
  have top := outermost _ _ _ _ _ h
  have cut := eq_add_of_le ha
  have dim := split (Γ := Γ) c z f a (monus k (succ a))
  ipra_rw [← cut] at dim using [subst_rows,subst_stride]
  have count : Γ ⊢[PRAAx] pw (succ z) (monus (succ k) (succ a)) ≐
      succ z*pw (succ z) (monus k (succ a)) := by
    ipra_rw [succ_monus_succ,Common.monus_succ_of_lt ha,pw_succ,mul_comm]
  have offset : Γ ⊢[PRAAx] stride c z f a k ≐ stride c z f a (succ k)*z := by
    unfold stride
    ipra_rw [Common.monus_succ_of_lt hk,pw_succ]
    ipra_ring
  have pos : Γ ⊢[PRAAx] le one (rows c z f k) := by ipra_pos with [hc,hz] using [rows]
  unfold constraint at old ⊢
  ipra_rw [count] at old using [subst_vanishes]
  ipra_rw [dim] at top using [subst_vanishes]
  ipra_rw [offset,dim] using [subst_vanishes,subst_peel]
  exact peel_preserves _ _ _ _ hz (le_congr (.eqRefl _) dim pos) top old

theorem peel_constraints (c z f k x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hk : Γ ⊢[PRAAx] lt k f) (h : Γ ⊢[PRAAx] constraints c z f (succ k) x) :
    Γ ⊢[PRAAx] constraints c z f k (peel (rows c z f k) z x) := by
  unfold constraints
  ipra_enter [ha] with [hc,hz,hk,h] using [subst_constraint,subst_constraints,subst_peel,subst_rows]
  exact peel_constraint _ _ _ _ _ _ hc hz hk ha h

theorem tensor_constraints (c z f x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] constraints c z f f (tensor c z f x) := by
  unfold constraints
  ipra_enter [ha] with [hc,hz] using [subst_constraint,SpreadRamifiedTensor.subst_tensor]
  unfold constraint stride
  ipra_rw [monus_self,pw_zero,Common.mul_one_right] using [subst_vanishes]
  exact axis _ _ _ _ _ hc hz ha

#print axioms tensor_constraints
#print axioms peel_constraints

end LeanProofs.IPRA.Analysis.SpreadRamifiedTrace
