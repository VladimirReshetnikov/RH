import IPRADerivations.Algebra.FiniteFields.Words.CompanionFrameStep
import IPRADerivations.Foundations.HighDigitSum
import IPRADerivations.Combinatorics.FrameMoments.FrameProducts

/-! # The exact count of split companion frames

For any target action T, adding block number k excludes exactly
(p^d)^k choices from the space of all intertwiners. The product
therefore vanishes at every length exceeding the dimension of this
space over the extension field. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Foundations.HighDigitSum (terms high_at high_sum)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Combinatorics.FrameMoments (frames frames_zero frames_succ subst_frames)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t k T M b : PTm n}

theorem companion_frame_choices (T : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k))) :
    let B := companionMatrix p d H
    Γ ⊢[PRAAx] ap2 (sumF (colB (terms (sgB frameBody)))) (size p t d)
      (pairT M (pairT (size p t (d*k)) (frameData p t d (succ k) T B))) ≐
      monus (homCount p t d T B) (pw (pw p d) k) * sg (inst2 frameBody M (frameData p t d k T B)) := by
  dsimp only
  ipra_cases (eq_or_ne (inst2 frameBody M (frameData p t d k T (companionMatrix p d H))) zero)
    as [bad,ok] with [h,hm]
  · refine Prf.eqTrans (sum_zero_of_bounded _ _ _ ?_) (mul_eq_zero_of_right (sg_of_zero bad)).eqSymm
    ipra_enter [hv] with [h,hm,bad] using [subst_valid,subst_size,subst_frameData,subst_companionMatrix]
    refine (high_at _ _ _ _ _).eqTrans ?_
    rw [inst2_sgB]
    exact sg_of_zero (companion_frame_rejected h hm hv bad)
  refine Prf.eqTrans ?_ ((congrMul (.eqRefl _) (sg_of_ne ok)).eqTrans (Common.mul_one_right _)).eqSymm
  refine Prf.eqTrans ?_ (choices_of_frame (base h) h.andE₂.andE₁ (field_chart h) hm ok)
  unfold outsideCount rank
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hv] with [h,hm,ok] using [subst_valid,subst_size,subst_frameData,subst_companionMatrix,
    subst_filterData,subst_frameResidual]
  refine (high_at _ _ _ _ _).eqTrans ?_
  rw [inst2_sgB,inst2_sgB]
  exact companion_frame_mark h hm hv ok

theorem companion_frame_succ (t k T : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    let B := companionMatrix p d H
    Γ ⊢[PRAAx] frameCount p t d (succ k) T B ≐
      frameCount p t d k T B * monus (homCount p t d T B) (pw (pw p d) k) := by
  dsimp only
  unfold frameCount rank
  have a := (congrAp2 powF (mul_succ (Γ := Γ) d k) (.eqRefl (pw p t))).eqTrans (pw_add _ _ _)
  refine (congrAp2 _ a (.eqRefl _)).eqTrans ((high_sum _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_) (IPRA.mul_comm _ _)
  ipra_enter [hm] with [h] using [subst_size,subst_frameData,subst_valid,subst_homCount,subst_companionMatrix]
  rw [inst2_sgB]
  exact (pB_at _ _ _ _).eqTrans (companion_frame_choices _ h hm)

theorem companion_frame_count (k : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (e : Γ ⊢[PRAAx] homCount p t d T (companionMatrix p d H) ≐ pw (pw p d) b) :
    Γ ⊢[PRAAx] frameCount p t d k T (companionMatrix p d H) ≐ frames (pw p d) b k := by
  ipra_induct k using [subst_frameCount,subst_frames,subst_companionMatrix]
  · exact (frameCount_zero _ _ _ _ (pos h)).eqTrans (frames_zero _ _).eqSymm
  ipra_step [ih] with [h,e] using [subst_frameCount,subst_frames,subst_valid,subst_homCount,
    subst_companionMatrix]
  exact (companion_frame_succ _ _ _ h).eqTrans
    ((congrMul ih (congrMonus e (.eqRefl _))).eqTrans (frames_succ _ _ _).eqSymm)

#print axioms companion_frame_succ
#print axioms companion_frame_count

end LeanProofs.IPRA.Algebra.FiniteFields
