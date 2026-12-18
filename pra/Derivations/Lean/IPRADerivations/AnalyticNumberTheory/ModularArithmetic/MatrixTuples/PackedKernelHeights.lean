import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelCount
import IPRADerivations.Combinatorics.FrameMoments.LiftWeights

/-! # Invariance of kernel heights under the block perturbation -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FrameMoments
  (height subst_height fixedSizes sameSizes subst_sameSizes)
open LeanProofs.IPRA.Combinatorics.PermutationAverage (moves_at)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t Q j x y w X Z : PTm n} {H A V C R : PTm 2}

def kernelHeights (H A V C : PTm 2) (p m d t Q j x y : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift t)) ⟶
    pw (Syn.shift Q) (height H (Syn.shift j) (Syn.shift x) (var 0)) ≐
    inst2 (lifts A V C) (var 0) (pairT (Syn.shift j) (liftData (Syn.shift p)
      (Syn.shift m) (Syn.shift d) (Syn.shift t) (Syn.shift Q) (Syn.shift y))))

ipra_subst kernelHeights [Syn.shift_subst,Syn.subst_shift,subst_size,subst_height,subst_inst2,subst_liftData]

theorem kernelHeights_at (h : Γ ⊢[PRAAx] kernelHeights H A V C p m d t Q j x y)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] pw Q (height H j x X) ≐ inst2 (lifts A V C) X (pairT j (liftData p m d t Q y)) := by
  unfold kernelHeights at h
  ipra_elim h at X with [hx] using [subst_size,subst_height,subst_inst2,subst_liftData]

theorem fixed_height_at (hp : Γ ⊢[PRAAx] le one p)
    (a : Γ ⊢[PRAAx] annihilates V R p m d t Q j y w)
    (h : Γ ⊢[PRAAx] kernelHeights H A V C p m d t Q j x y)
    (hz : Γ ⊢[PRAAx] lt Z (size p m d)) (hx : Γ ⊢[PRAAx] lt X (size p m t)) :
    Γ ⊢[PRAAx] pw Q (height H j x X) ≐
      pw Q (height H j x (inst2 (move R false) X (pairT Z (pairT j (moveData p m d t w))))) := by
  have e := moves_at (move_permutations R m d t w j hp) hz
  have k := kernelHeights_at h (embeds_at e hx).andE₁
  exact (kernelHeights_at h hx).eqTrans ((lifts_fixed A C X Z hp a).eqSymm.eqTrans k.eqSymm)

theorem fixed_heights (hp : Γ ⊢[PRAAx] le one p)
    (a : Γ ⊢[PRAAx] annihilates V R p m d t Q j y w)
    (h : Γ ⊢[PRAAx] kernelHeights H A V C p m d t Q j x y) :
    Γ ⊢[PRAAx] fixedSizes H (move R false) (size p m t) (size p m d)
      Q j x (moveData p m d t w) := by
  unfold fixedSizes
  ipra_enter [hz] with [hp,a,h] using [subst_size,subst_moveData,subst_sameSizes,
    subst_annihilates,subst_kernelHeights]
  unfold sameSizes
  ipra_enter [hx] with [hp,a,h,hz] using [subst_size,subst_moveData,subst_annihilates,subst_kernelHeights]
  exact fixed_height_at hp a h hz hx

#print axioms fixed_heights

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
