import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftStages

/-! # Construct the height and all kernel steps from coset comparisons -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FrameMoments (liftHeight initialSize history
  history_power history_transition subst_initialSize subst_history rises subst_rises)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t Q j b K y w X u v : PTm n} {A V W C R P D G F : PTm 2}

def compareAll (A V W C P D G F : PTm 2) (p m d t Q j y u v : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift t)) ⟶
    comparison A V W C P D G F (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift t)
      (Syn.shift Q) (Syn.shift j) (Syn.shift y) (var 0) (Syn.shift u) (Syn.shift v))

def cosetStep (A V W C R P D G F : PTm 2) (p m d t Q j y w u v : PTm n) :=
  annihilates V R p m d t Q j y w ⋏ sections W C R p m d t Q j y w ⋏
    compareAll A V W C P D G F p m d t Q j y u v

def cosetSteps (A V W C R P D G F : PTm 2) (p m d t Q b K y w u v : PTm n) :=
  initialSize (lifts A V C) (size p m t) Q b (liftData p m d t Q y) ⋏
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    cosetStep A V W C R P D G F (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift t)
      (Syn.shift Q) (var 0) (Syn.shift y) (Syn.shift w) (Syn.shift u) (Syn.shift v))

ipra_subst compareAll [Syn.shift_subst,Syn.subst_shift,subst_comparison,subst_size]
ipra_subst cosetStep [subst_annihilates,subst_sections,subst_compareAll]
ipra_subst cosetSteps [Syn.shift_subst,Syn.subst_shift,subst_initialSize,subst_cosetStep,subst_size,subst_liftData]

theorem compareAll_at (h : Γ ⊢[PRAAx] compareAll A V W C P D G F p m d t Q j y u v)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] comparison A V W C P D G F p m d t Q j y X u v := by
  unfold compareAll at h
  ipra_elim h at X with [hx] using [subst_comparison,subst_size]

theorem cosetSteps_at (h : Γ ⊢[PRAAx] cosetSteps A V W C R P D G F p m d t Q b K y w u v)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cosetStep A V W C R P D G F p m d t Q j y w u v := by
  have a := h.andE₂
  ipra_elim a at j with [hj] using [subst_cosetStep]

theorem coset_history (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] cosetSteps A V W C R P D G F p m d t Q b K y w u v) :
    Γ ⊢[PRAAx] history (lifts A V C) (lifts A W C) (size p m t) Q b K
      (liftData p m d t Q y) (liftData p m d t Q y) := by
  refine .andI h.andE₁ ?_
  ipra_enter [hj] with [hq,h] using [subst_cosetSteps,subst_rises,subst_size,subst_liftData]
  have a := (cosetSteps_at h hj).andE₂.andE₂
  unfold rises
  ipra_enter [hx] with [hq,a] using [subst_compareAll,subst_size,subst_liftData]
  exact kernel_increase hq (compareAll_at a hx)

theorem coset_kernel_steps (hq : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] cosetSteps A V W C R P D G F p m d t Q b K y w u v) :
    Γ ⊢[PRAAx] kernelSteps (liftHeight (lifts A W C)) A V W C R p m d t Q K
      (pairT b (liftData p m d t Q y)) y w := by
  have e := coset_history hq h
  unfold kernelSteps
  ipra_enter [hj] with [hq,hb,h,e] using [subst_cosetSteps,subst_kernelStep,subst_history,
    subst_size,subst_liftData]
  have a := cosetSteps_at h hj
  refine .andI ?_ (.andI a.andE₁ (.andI a.andE₂.andE₁ (history_transition hq hb e hj)))
  unfold kernelHeights
  ipra_enter [hx] with [hq,e,hj] using [subst_history,subst_size,subst_liftData]
  exact history_power hq e (le_of_lt hj) hx

#print axioms coset_history
#print axioms coset_kernel_steps

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
