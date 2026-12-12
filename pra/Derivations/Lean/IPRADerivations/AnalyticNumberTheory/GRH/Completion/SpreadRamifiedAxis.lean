import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedTraceStep
import IPRADerivations.Foundations.BoundedInductTactic

/-! Every coordinate of the output grid has zero line sum. Choose
the axis when it first expands and preserve that line identity
through all later transpositions. The f coordinates are numbered
from the innermost expanded axis outwards. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTrace

open_ipra
open SpreadRamifiedArray (transform subst_transform)
open SpreadRamifiedTensor (stage tensor advance rows subst_rows subst_stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stride (c z f a k : PTm n) := c*pw (succ z) a*pw z (monus f k)
ipra_subst stride

def along (c z f x a r : PTm n) :=
  vanishes (succ z) (stride c z f a (succ a+r)) (pw (succ z) r) (stage c z f x (succ a+r))
ipra_subst along

theorem initial (c z f x a : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] along c z f x a zero := by
  have size : Γ ⊢[PRAAx] le one (rows c z f a) := by ipra_pos with [hc,hz] using [rows]
  unfold along
  ipra_rw* [add_zero,pw_zero,advance c z f x a] using [subst_vanishes,subst_stage,subst_stride]
  exact first _ _ _ size

theorem split (c z f a r : PTm n) :
    Γ ⊢[PRAAx] rows c z f (succ a+r) ≐
      pw (succ z) r*succ z*stride c z f a (succ (succ a+r)) := by
  unfold rows stride
  ipra_rw [pw_add,pw_succ]
  ipra_ring

theorem next (c z f x a r : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hk : Γ ⊢[PRAAx] lt (succ a+r) f) (h : Γ ⊢[PRAAx] along c z f x a r) :
    Γ ⊢[PRAAx] along c z f x a (succ r) := by
  let R := pw (succ z) r
  let N := stride c z f a (succ (succ a+r))
  have old : Γ ⊢[PRAAx] stride c z f a (succ a+r) ≐ N*z := by
    unfold N stride
    ipra_rw [Common.monus_succ_of_lt hk,pw_succ]
    ipra_ring
  have expanded : Γ ⊢[PRAAx] pw (succ z) (succ r) ≐ succ z*R :=
    (pw_succ _ _).eqTrans (mul_comm _ _)
  unfold along at h ⊢
  ipra_rw [old] at h using [subst_vanishes]
  ipra_rw* [add_succ,advance c z f x (succ a+r),split,expanded] using
    [subst_vanishes,subst_stride,subst_stage,subst_transform]
  exact preserve _ _ _ _ (by ipra_pos using [R]) (by ipra_pos with [hc,hz] using [N,stride]) h

theorem iterate (c z f x a t : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (ht : Γ ⊢[PRAAx] le (succ a+t) f) : Γ ⊢[PRAAx] along c z f x a t := by
  ipra_binduct_upto t using [subst_along]
  · exact initial _ _ _ _ _ hc hz
  · ipra_step [ih,hi] with [hc,hz,ht] using [subst_along]
    refine next _ _ _ _ _ _ hc hz (lt_of_lt_of_le ?_ ht) ih
    exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hi)

theorem axis (c z f x a : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ha : Γ ⊢[PRAAx] lt a f) :
    Γ ⊢[PRAAx] vanishes (succ z) (c*pw (succ z) a) (pw (succ z) (monus f (succ a)))
      (tensor c z f x) := by
  have cut := eq_add_of_le ha
  have h := iterate c z f x a (monus f (succ a)) hc hz
    (le_congr cut (.eqRefl _) (le_refl _))
  have endSize : Γ ⊢[PRAAx] stride c z f a f ≐ c*pw (succ z) a := by
    unfold stride
    ipra_rw [monus_self,pw_zero]
    ipra_ring
  unfold along at h
  ipra_rw* [← cut,endSize] at h using [subst_vanishes,subst_stride,subst_stage]
  exact h

#print axioms axis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTrace
