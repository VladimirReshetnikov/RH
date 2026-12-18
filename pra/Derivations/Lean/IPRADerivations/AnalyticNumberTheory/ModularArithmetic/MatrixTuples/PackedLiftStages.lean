import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelHeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftAverage
import IPRADerivations.Combinatorics.FrameMoments.LiftAveraging

/-! # Kernel and coset equations suffice for the averaging stages

V enumerates the old lower components and W those of the next coset.
For each stage a single map R must kill the former and retract the
latter. This discharges all change-of-variables and averaging tests. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FrameMoments (transition subst_transition
  liftStage subst_liftStage liftStages)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t Q K j x y w : PTm n} {H A V W C R : PTm 2}

def kernelStep (H A V W C R : PTm 2) (p m d t Q j x y w : PTm n) :=
  kernelHeights H A V C p m d t Q j x y ⋏
  annihilates V R p m d t Q j y w ⋏
  sections W C R p m d t Q j y w ⋏
  transition H (lifts A W C) (size p m t) Q j x (liftData p m d t Q y)

def kernelSteps (H A V W C R : PTm 2) (p m d t Q K x y w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    kernelStep H A V W C R (Syn.shift p) (Syn.shift m) (Syn.shift d) (Syn.shift t)
      (Syn.shift Q) (var 0) (Syn.shift x) (Syn.shift y) (Syn.shift w))

ipra_subst kernelStep [subst_kernelHeights,subst_annihilates,subst_sections,subst_transition,
  subst_size,subst_liftData]
ipra_subst kernelSteps [Syn.shift_subst,Syn.subst_shift,subst_kernelStep]

theorem kernelStep_at (h : Γ ⊢[PRAAx] kernelSteps H A V W C R p m d t Q K x y w)
    (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] kernelStep H A V W C R p m d t Q j x y w := by
  unfold kernelSteps at h
  ipra_elim h at j with [hj] using [subst_kernelStep]

theorem kernel_stage (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] kernelStep H A V W C R p m d t Q j x y w) :
    Γ ⊢[PRAAx] liftStage H (lifts A W C) (move R false) (move R true)
      (size p m t) (size p m d) Q j x (liftData p m d t Q y) (moveData p m d t w) := by
  have h1 := le_trans Common.one_le_two hp
  exact .andI (move_permutations R m d t w j h1)
    (.andI (fixed_heights h1 h.andE₂.andE₁ h.andE₁)
      (.andI (lift_average A hp h.andE₂.andE₂.andE₁) h.andE₂.andE₂.andE₂))

theorem kernel_stages (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] kernelSteps H A V W C R p m d t Q K x y w) :
    Γ ⊢[PRAAx] liftStages H (lifts A W C) (move R false) (move R true)
      (size p m t) (size p m d) Q K x (liftData p m d t Q y) (moveData p m d t w) := by
  unfold liftStages
  ipra_enter [hj] with [hp,h] using [subst_liftStage,subst_size,subst_liftData,subst_moveData,
    subst_kernelSteps]
  exact kernel_stage hp (kernelStep_at h hj)

#print axioms kernel_stages

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
