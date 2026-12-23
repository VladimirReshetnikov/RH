import IPRADerivations.Algebra.FiniteFields.Words.CompanionFrameStep
import IPRADerivations.Algebra.FiniteFields.Words.CompanionKernelPair
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameCompletion

/-! # Extending a prescribed companion frame to a basis

The number of available blocks is positive up to the dimension of the
intertwiner space. In particular every representative on the list of
images for the dual companion action has a computable completion. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open FrameImages (member subst_member outsideBlock outsideBlock_spec grow grow_zero grow_succ
  subst_grow completion completes completion_spec representative representative_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t T s k i X : PTm n}

theorem companion_frame_next (h : Γ ⊢[PRAAx] valid p d H)
    (count : Γ ⊢[PRAAx] homCount p t d T (companionMatrix p d H) ≐ pw (pw p d) s)
    (m : Γ ⊢[PRAAx] member p t d k T (companionMatrix p d H) X) (hk : Γ ⊢[PRAAx] lt k s) :
    let B := companionMatrix p d H
    Γ ⊢[PRAAx] member p t d (succ k) T B (horizontal p t (d*k) X (outsideBlock p t d k T B X)) := by
  have hd := h.andE₂.andE₁
  have a := (choices_of_frame (base h) hd (field_chart h) m.andE₁ m.andE₂).eqTrans
    (congrMonus count (.eqRefl _))
  have room := Common.one_le_monus_of_lt _ _ (pw_lt_pw_exp (le_trans (base h) (le_base_pw hd)) hk)
  have v := outsideBlock_spec (le_congr (.eqRefl _) a.eqSymm room)
  exact .andI (horizontal_lt (IPRA.mul_succ _ _) m.andE₁ v.andE₁)
    (companion_frame_append h m.andE₁ v.andE₁ m.andE₂ v.andE₂)

theorem companion_frame_grow (h : Γ ⊢[PRAAx] valid p d H)
    (count : Γ ⊢[PRAAx] homCount p t d T (companionMatrix p d H) ≐ pw (pw p d) s)
    (m : Γ ⊢[PRAAx] member p t d k T (companionMatrix p d H) X) (hi : Γ ⊢[PRAAx] le (k+i) s) :
    Γ ⊢[PRAAx] member p t d (k+i) T (companionMatrix p d H)
      (grow p t d k T (companionMatrix p d H) X i) := by
  ipra_induct_upto i (⟨trivial,trivial,trivial⟩) using [subst_grow,subst_member,subst_companionMatrix]
  · ipra_rw [grow_zero,IPRA.add_zero] using [subst_member]
    exact m
  ipra_step [ih,hs] with [h,count,hi] using
    [subst_grow,subst_member,subst_companionMatrix,subst_valid,subst_homCount]
  ipra_rw [grow_succ,add_succ] using [subst_member]
  exact companion_frame_next h count ih
    (le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hs)) hi)

theorem companion_frame_complete (h : Γ ⊢[PRAAx] valid p d H)
    (hT : Γ ⊢[PRAAx] lt T (size p (d*s) (d*s)))
    (full : Γ ⊢[PRAAx] homCount p (d*s) d T (companionMatrix p d H) ≐ pw p (d*s))
    (m : Γ ⊢[PRAAx] member p (d*s) d k T (companionMatrix p d H) X) :
    let B := companionMatrix p d H
    Γ ⊢[PRAAx] completes p d k s T B X (completion p d k s T B X) := by
  have inv := (frameInverse_spec (of_frameBody m.andE₂).andE₂).andE₂
  have hk := Common.mul_cancel_le h.andE₂.andE₁ (width_le_height (base h) inv)
  have span := eq_add_of_le hk
  have result := companion_frame_grow h (full.eqTrans (pw_pow p d s).eqSymm) m
    (le_congr span (.eqRefl _) (le_refl s))
  ipra_rw [← span] at result using [subst_member]
  exact completion_spec (base h) hT m.andE₁ hk result

theorem dual_representative_completion (h : Γ ⊢[PRAAx] valid p d H)
    (hi : Γ ⊢[PRAAx] lt i (FrameImages.count p (d*s) d k (dualBlocks p d H s) (companionMatrix p d H))) :
    let T := dualBlocks p d H s
    let B := companionMatrix p d H
    let X := representative p (d*s) d k T B i
    Γ ⊢[PRAAx] completes p d k s T B X (completion p d k s T B X) :=
  companion_frame_complete h (transpose_lt _ _ _ (pos h)) (dual_blocks_full s h)
    (representative_spec hi).andE₁

#print axioms companion_frame_next
#print axioms companion_frame_grow
#print axioms companion_frame_complete
#print axioms dual_representative_completion

end LeanProofs.IPRA.Algebra.FiniteFields
