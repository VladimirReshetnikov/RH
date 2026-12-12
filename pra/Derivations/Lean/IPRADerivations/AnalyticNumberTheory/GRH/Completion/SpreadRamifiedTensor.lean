import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedTranspose
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OrderTactics

/-! Iterate the transposed difference transform on an arbitrary
product of f cyclic factors with c blocks. After i steps there are
i expanded axes of length z+1 and f−i free axes of length z. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open SpreadRamifiedArray (transform subst_transform norm subst_norm step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (c z f i : PTm n) := c*pw (succ z) i*pw z (monus f i)
def rows (c z f i : PTm n) := c*pw (succ z) i*pw z (monus f (succ i))

ipra_subst width
ipra_subst rows

def params (c z f x : PTm n) := pairT c (pairT z (pairT f x))

def start : PTm 1 := sndT (sndT (sndT (var 0)))

def expand : PTm 3 :=
  let p : PTm 3 := var 2
  let z := fstT (sndT p)
  transform (rows (fstT p) z (fstT (sndT (sndT p))) (var 0)) z (var 1)

def stage (c z f x i : PTm n) := ap2 (rec2 start expand) i (params c z f x)

def tensor (c z f x : PTm n) := stage c z f x f

ipra_subst stage [params]
ipra_subst tensor

theorem initial (c z f x : PTm n) :
    Γ ⊢[PRAAx] stage c z f x zero ≐ x := by
  ipra_eval [stage,start,params]

theorem advance (c z f x i : PTm n) :
    Γ ⊢[PRAAx] stage c z f x (succ i) ≐ transform (rows c z f i) z (stage c z f x i) := by
  ipra_eval [stage,expand,params,subst_transform,subst_rows]

theorem incoming (c z f i : PTm n) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] width c z f i ≐ rows c z f i*z := by
  unfold width rows
  ipra_rw [Common.monus_succ_of_lt hi,pw_succ]
  ipra_ring

theorem outgoing (c z f i : PTm n) :
    Γ ⊢[PRAAx] width c z f (succ i) ≐ succ z*rows c z f i := by
  unfold width rows
  ipra_rw [pw_succ]
  ipra_ring

theorem stage_bound (c z f x i : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] le (norm (width c z f i) (stage c z f x i))
      (succ z*(succ z*norm (width c z f (succ i)) (stage c z f x (succ i)))) := by
  have hK : Γ ⊢[PRAAx] le one (rows c z f i) := by
    ipra_pos with [hc,hz] using [rows]
  ipra_rw [incoming c z f i hi,outgoing,advance] using [norm,SpreadRamifiedDifference.energy]
  exact step _ _ _ hK

private theorem accumulate (A B C z i : PTm n)
    (ih : Γ ⊢[PRAAx] le A (pw (succ z) i*(pw (succ z) i*B)))
    (h : Γ ⊢[PRAAx] le B (succ z*(succ z*C))) :
    Γ ⊢[PRAAx] le A (pw (succ z) (succ i)*(pw (succ z) (succ i)*C)) := by
  ipra_rw* [pw_succ]
  exact le_trans ih (le_congr (.eqRefl _) (by ipra_ring)
    (mul_le_mul_left (pw (succ z) i) (mul_le_mul_left (pw (succ z) i) h)))

theorem bound_upto (c z f x t : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ht : Γ ⊢[PRAAx] le t f) :
    Γ ⊢[PRAAx] le (norm (c*pw z f) x)
      (pw (succ z) t*(pw (succ z) t*norm (width c z f t) (stage c z f x t))) := by
  ipra_induct_upto t using [subst_stage,subst_norm,subst_width]
  · have dim : Γ ⊢[PRAAx] width c z f zero ≐ c*pw z f := by
      unfold width
      ipra_rw [pw_zero,monus_zero]
      ipra_ring
    ipra_rw* [pw_zero,dim,initial] using [norm,SpreadRamifiedDifference.energy]
    ipra_le!
  · ipra_step [ih,hi] with [hc,hz,ht] using [subst_stage,subst_norm,subst_width]
    exact accumulate _ _ _ _ _ ih (stage_bound _ _ _ _ _ hc hz (lt_of_lt_of_le hi ht))

theorem lower (c z f x : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] le (norm (c*pw z f) x)
      (pw (succ z) f*(pw (succ z) f*norm (c*pw (succ z) f) (tensor c z f x))) := by
  have dim : Γ ⊢[PRAAx] width c z f f ≐ c*pw (succ z) f := by
    unfold width
    ipra_rw [monus_self,pw_zero]
    ipra_ring
  have h := bound_upto c z f x f hc hz (le_refl _)
  ipra_rw [dim] at h using [norm,SpreadRamifiedDifference.energy]
  exact h

#print axioms lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor
