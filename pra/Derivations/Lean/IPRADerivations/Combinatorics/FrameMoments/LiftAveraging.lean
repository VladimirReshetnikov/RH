import IPRADerivations.Combinatorics.FrameMoments.LiftWeights
import IPRADerivations.Combinatorics.PermutationRecurrence

/-! # Cancellation from a sequence of kernel extensions

At each stage the permutations preserve the old kernel size. The
average number of lifts is Q^j, and the new size agrees with the
fiber count. The candidate weight is read only at the last stage. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open PermutationAverage (moves average stages subst_moves subst_average subst_stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M B Q K x y u z : PTm n} {t L p q : PTm 2} {f : ZB}

def liftStage (t L p q : PTm 2) (M B Q j x y u : PTm n) :=
  moves p q M B (pairT j u) ⋏
  fixedSizes t p M B Q j x u ⋏
  average L p M B (pw Q j) (pairT j y) (pairT j u) ⋏
  transition t L M Q j x y

def liftStages (t L p q : PTm 2) (M B Q K x y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    liftStage t L p q (Syn.shift M) (Syn.shift B) (Syn.shift Q) (var 0)
      (Syn.shift x) (Syn.shift y) (Syn.shift u))

def finalWeights (f : ZB) (t : PTm 2) (M Q K z x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    ZT.eq (f.val (var 0) (Syn.shift z))
      (alternatingProduct (Syn.shift Q) (pred (height t (Syn.shift K) (Syn.shift x) (var 0)))))

ipra_subst liftStage [subst_moves,subst_fixedSizes,subst_average,subst_transition]
ipra_subst liftStages [Syn.shift_subst,Syn.subst_shift,subst_liftStage]
ipra_subst finalWeights [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZB.subst_val,
  subst_alternatingProduct,subst_height]

theorem primary_stages (hq : Γ ⊢[PRAAx] le two Q)
    (h : Γ ⊢[PRAAx] liftStages t L p q M B Q K x y u) :
    Γ ⊢[PRAAx] stages (primaryWeight t) L p q M B Q K (pairT Q x) y u := by
  unfold liftStages at h
  unfold stages
  ipra_enter [hj] with [hq] using [subst_stage]
  have a := h.allOpen.wk.impE hj
  exact .andI a.andE₁ (.andI (primary_invariant hq a.andE₂.andE₁)
    (.andI a.andE₂.andE₂.andE₁ (primary_update hq a.andE₂.andE₂.andE₂)))

theorem cancel_lifts (hq : Γ ⊢[PRAAx] le two Q) (hb : Γ ⊢[PRAAx] le one B)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] liftStages t L p q M B Q K x y u)
    (a : Γ ⊢[PRAAx] finalWeights f t M Q K z x) :
    Γ ⊢[PRAAx] ZT.eq (f.sum M z) (ZT.ofNat zero) := by
  apply ZT.derive
  refine Eq.trans ?_ (ZT.toZ_eq (PermutationAverage.total_zero hb hk (primary_stages hq h)))
  refine ZB.toZ_sum_congr _ _ _ _ _ ?_
  unfold finalWeights at a
  ipra_enter [hi]
  apply ZT.derive
  exact (ZT.toZ_eq (a.allOpen.wk.impE hi)).trans (ZT.toZ_eq (primary_at _ _ _ _ _)).symm

#print axioms cancel_lifts

end LeanProofs.IPRA.Combinatorics.FrameMoments
