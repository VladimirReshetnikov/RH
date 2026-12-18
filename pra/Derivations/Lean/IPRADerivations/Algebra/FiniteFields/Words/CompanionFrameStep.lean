import IPRADerivations.Algebra.FiniteFields.Words.CompanionExtension
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFramePrefix

/-! # Extending an invariant frame by exactly one companion block -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t k T M V : PTm n}

theorem companion_frame_append (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k))) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T (companionMatrix p d H)) ≐ zero))
    (a : Γ ⊢[PRAAx] neg (inst2 outsideTest V (choiceData p t d k T (companionMatrix p d H) M) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 frameBody (horizontal p t (d*k) M V)
      (frameData p t d (succ k) T (companionMatrix p d H)) ≐ zero) := by
  have mi := of_frameBody e
  have vi := of_outside a
  have b := companion_extension h hm (frameInverse_spec mi.andE₂).andE₂ mi.andE₁ vi.andE₁ vi.andE₂
  exact frameBody_of (intertwines_append (base h) h.andE₂.andE₁ hm mi.andE₁ vi.andE₁)
    (horizontal_frame (base h) (mul_succ _ _) hm hv mi.andE₂ b.andE₂ b.andE₁)

theorem companion_frame_prefix (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k))) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] neg (inst2 frameBody (horizontal p t (d*k) M V)
      (frameData p t d (succ k) T (companionMatrix p d H)) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T (companionMatrix p d H)) ≐ zero) ⋏
      neg (inst2 outsideTest V (choiceData p t d k T (companionMatrix p d H) M) ≐ zero) :=
  frame_prefix (base h) h.andE₂.andE₁ (matrix_lt _ h) hm hv e

theorem companion_frame_rejected (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k))) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] inst2 frameBody M (frameData p t d k T (companionMatrix p d H)) ≐ zero) :
    Γ ⊢[PRAAx] inst2 frameBody (horizontal p t (d*k) M V)
      (frameData p t d (succ k) T (companionMatrix p d H)) ≐ zero := by
  ipra_cases (eq_or_ne (inst2 frameBody (horizontal p t (d*k) M V)
    (frameData p t d (succ k) T (companionMatrix p d H))) zero) as [bad,ok] with [h,hm,hv,e]
  · exact bad
  exact .botE _ ((companion_frame_prefix h hm hv ok).andE₁.impE e)

theorem companion_frame_mark (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k))) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T (companionMatrix p d H)) ≐ zero)) :
    Γ ⊢[PRAAx] sg (inst2 frameBody (horizontal p t (d*k) M V)
      (frameData p t d (succ k) T (companionMatrix p d H))) ≐
      sg (inst2 outsideTest V (choiceData p t d k T (companionMatrix p d H) M)) := by
  ipra_cases (eq_or_ne (inst2 outsideTest V (choiceData p t d k T (companionMatrix p d H) M)) zero)
    as [bad,ok] with [h,hm,hv,e]
  · refine Prf.eqTrans (sg_of_zero ?_) (sg_of_zero bad).eqSymm
    ipra_cases (eq_or_ne (inst2 frameBody (horizontal p t (d*k) M V)
      (frameData p t d (succ k) T (companionMatrix p d H))) zero) as [eq,ne] with [h,hm,hv,bad]
    · exact eq
    exact .botE _ ((companion_frame_prefix h hm hv ne).andE₂.impE bad)
  exact (sg_of_ne (companion_frame_append h hm hv e ok)).eqTrans (sg_of_ne ok).eqSymm

#print axioms companion_frame_mark

end LeanProofs.IPRA.Algebra.FiniteFields
