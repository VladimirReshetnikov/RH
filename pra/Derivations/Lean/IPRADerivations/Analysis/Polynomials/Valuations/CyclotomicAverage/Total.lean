import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Charge

/-!
# One-step control of the sum of clipped evaluations

For a fixed target G every contribution is clipped to [G,G+1].
If the pivot is already small the total equals M·G. Otherwise one
deflation costs at most the uniform grid charge, regardless of the
degree of the polynomial or the number of its zero evaluations.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open PrimePowerGauss (denom subst_denom lossBody loss_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h N X r G i b : PTm n}

def params (p U m H h N X r G : PTm n) := pairT (args p U m H h N X) (pairT r G)
ipra_subst params [subst_args]

def clipped : PTm 2 :=
  let a := fstT (fstT (var (n := 2) 1))
  let b := sndT (fstT (var (n := 2) 1))
  let c := sndT (var (n := 2) 1)
  valClip (sndT c) (valFin one one)
    (score (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
      (fstT (fstT b)) (sndT (fstT b)) (sndT b) (fstT c) (var 0))

def total (p U m H h N X r G : PTm n) :=
  valSum clipped (pw p h) (params p U m H h N X r G)
ipra_subst total [subst_valSum,subst_params]

theorem clipped_at (p U m H h N X r G i : PTm n) :
    Γ ⊢[PRAAx] inst2 clipped i (params p U m H h N X r G) ≐
      valClip G (valFin one one) (score p U m H h N X r i) := by
  ipra_eval [clipped,params,args,subst_valClip,subst_score,subst_valFin]

theorem total_low
    (lo : Γ ⊢[PRAAx] valLE (score p U m H h N X r (pivot p U m H h N X)) G) :
    Γ ⊢[PRAAx] valEq (total p U m H h N X r G) (valNatMul (pw p h) G) := by
  refine valSum_const _ _ _ _ ?_
  ipra_enter [hi] with [lo] using
    [subst_valEq,subst_inst2,subst_params,subst_valLE,subst_score,subst_pivot]
  ipra_rw [clipped_at] using [subst_valEq]
  exact .andI (valClip_low _ (valLE_trans (score_le_pivot _ _ _ _ _ _ hi) lo)) (valClip_lower _ _ _)

private theorem left (r G : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] SymmetricLoss.left clipped clipped lossBody (params p U m H h N X r G)
      (params p U m H h N (next p U m H h N X) (succ r) G)
      (pairT p (denom p h)) (pivot p U m H h N X) := by
  unfold SymmetricLoss.left
  ipra_enter [hi] with [s] using [subst_valid,subst_valLE,subst_valAdd,subst_inst2,
    subst_params,subst_next,subst_pivot,subst_denom]
  ipra_rw [clipped_at,clipped_at,loss_at] using [subst_valLE,subst_valAdd]
  exact valClip_mono_add _ _ (before_pivot _ s hi)

private theorem right_at (r G : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (e : Γ ⊢[PRAAx] pw p h ≐ succ (pivot p U m H h N X)+b) (hi : Γ ⊢[PRAAx] lt i b) :
    let j := succ (pivot p U m H h N X)+i
    Γ ⊢[PRAAx] valLE (inst2 clipped j (params p U m H h N X r G))
      (valAdd (inst2 clipped j (params p U m H h N (next p U m H h N X) (succ r) G))
        (inst2 lossBody i (pairT p (denom p h)))) := by
  let a := pivot p U m H h N X
  have h1 : Γ ⊢[PRAAx] succ a+i ≐ a+succ i := by ipra_ring
  have h2 : Γ ⊢[PRAAx] lt (a+succ i) (pw p h) := by ipra_le sl hi with natEq e
  dsimp only
  ipra_rw [h1,clipped_at,clipped_at,loss_at] using [subst_inst2,subst_valLE,subst_valAdd]
  exact valClip_mono_add _ _ (after_pivot _ s h2)

private theorem right (r G : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (e : Γ ⊢[PRAAx] pw p h ≐ succ (pivot p U m H h N X)+b) :
    Γ ⊢[PRAAx] SymmetricLoss.right clipped clipped lossBody (params p U m H h N X r G)
      (params p U m H h N (next p U m H h N X) (succ r) G)
      (pairT p (denom p h)) (pivot p U m H h N X) b := by
  unfold SymmetricLoss.right
  ipra_enter [hi] with [s,e] using [subst_valid,subst_valLE,subst_valAdd,subst_inst2,
    subst_params,subst_next,subst_pivot,subst_denom]
  exact right_at _ _ s e hi

theorem total_step (r G : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] valLE (total p U m H h N X r G)
      (valAdd (total p U m H h N (next p U m H h N X) (succ r) G) (charge p h)) := by
  let a := pivot p U m H h N X
  let b := monus (pw p h) (succ a)
  have e : Γ ⊢[PRAAx] pw p h ≐ succ a+b := eq_add_of_le (pivot_lt s)
  have small : Γ ⊢[PRAAx] lt (a+b) (pw p h) := by ipra_le sl (le_refl a) with natEq e
  unfold total
  ipra_rw [e] using [subst_valLE,subst_valSum,subst_valAdd]
  refine valLE_trans (SymmetricLoss.sum_bound (left r G s) ?_ (right r G s e))
    (valAdd_mono (valLE_refl _) (loss_charge s.andE₁.andE₁ small))
  ipra_rw [clipped_at,clipped_at] using [subst_valLE,subst_valAdd]
  exact valClip_change _ _ _ _

#print axioms total_low
#print axioms total_step

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
