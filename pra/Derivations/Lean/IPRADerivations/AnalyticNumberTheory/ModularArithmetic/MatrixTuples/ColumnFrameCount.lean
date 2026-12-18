import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedInvariantFrames

/-! # The prefix sum counts split intertwining frames

The equality holds for any repeated block, without an irreducibility
or invertibility hypothesis on it. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field subst_field groupWord subst_groupWord survivors subst_survivors word_belongs)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB one_ne_zero)
open LeanProofs.IPRA.Foundations.NaturalGram (dot terms_at)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Signum (sg)
open PackedRectangle (mul copies frameBody frameData frameCount frameBody_of of_frameBody
  subst_frameData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d r j a M : PTm n}

theorem frame_mark (T B : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] le (d*j) N) (hm : Γ ⊢[PRAAx] lt M (pw (pw p N) (d*j))) :
    Γ ⊢[PRAAx] eqb (mul p N N (d*j) T M) (mul p N (d*j) (d*j) M (copies p d j B)) *
      sg (inst2 keep M (data p N (d*j))) ≐ sg (inst2 frameBody M (frameData p N d j T B)) := by
  ipra_cases (eq_or_ne (inst2 frameBody M (frameData p N d j T B)) zero)
    as [bad,ok] with [hf,hi,hm]
  · refine Prf.eqTrans ?_ (sg_of_zero bad).eqSymm
    ipra_cases (eq_or_ne (inst2 keep M (data p N (d*j))) zero) as [no,yes] with [hf,hi,hm,bad]
    · exact mul_eq_zero_of_right (sg_of_zero no)
    have ha := frame_of_independent hf hi hm (of_kept yes)
    exact mul_eq_zero_of_left (eqb_of_ne (.impI ((frameBody_of .hyp0 ha.wk).impE bad.wk)))
  have h := of_frameBody ok
  have k := kept (independent_of_frame hf.andE₁ hi h.andE₂)
  exact (congrMul (eqb_of_eq h.andE₁) (sg_of_ne (.impI (one_ne_zero _ (k.wk.eqSymm.eqTrans .hyp0))))).eqTrans
    ((Common.mul_one_right _).eqTrans (sg_of_ne ok).eqSymm)

theorem frameSum_eq_count (B y : PTm n) (hf : Γ ⊢[PRAAx] field p (d*r))
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le j r)
    (ha : Γ ⊢[PRAAx] lt a (survivors p (d*r) one)) :
    Γ ⊢[PRAAx] frameSum test p (d*r) (d*j) (pairT a (pairT j
        (inputs p (d*r) d (copiesMatrix p d r B) y))) ≐
      frameCount p (d*r) d j (code p (d*r) (groupWord p (d*r) one a)) B := by
  have hg := (word_belongs _ _ _ _ hf ha).andE₁
  unfold frameSum dot frameCount rank
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hf,hd,hj,hg] using [subst_field,subst_inputs,subst_copiesMatrix,subst_data,
    subst_code,subst_groupWord,subst_frameData,LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular.subst_volume]
  refine (terms_at _ _ _ _ _).eqTrans ?_
  rw [inst2_sgB,inst2_sgB]
  exact (congrMul ((test_at _ _ _ _ _ _ _ _).eqTrans
    (packed_intertwines _ _ hf.andE₁ hd hf.andE₂.andE₁ hj hg)) (.eqRefl _)).eqTrans
      (frame_mark _ _ hf (mul_le_mul_left _ hj) hm)

#print axioms frameSum_eq_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
