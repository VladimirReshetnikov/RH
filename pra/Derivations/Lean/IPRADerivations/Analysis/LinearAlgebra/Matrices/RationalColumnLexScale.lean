import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnLex

/-! # Positive dilation preserves and reflects lexicographic order

On integral columns common dilation preserves the ties in every
prefix and the order at the next coordinate. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnComparison

open_ipra
open LeanProofs.IPRA.Foundations.SignedLex
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (subst_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y U V d i q : PTm n}
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

theorem agree_scale_iff (hq : Γ ⊢[PRAAx] le one q) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] Fm.iff (agree reader (scaleMat (natCode q) X d one) (scaleMat (natCode q) Y d one) i)
      (agree reader X Y i) := by
  apply Prf.iffI
  · ipra_enter [h,hj] with [hq,ix,iy,hi] using [subst_integerRect,subst_scaleMat,subst_natCode,subst_agree,subst_same]
    rw [same_coord]
    exact (scale_eq_iff hq ix iy (lt_of_lt_of_le hj hi)).iffMp (agree_coord h hj)
  · ipra_enter [h,hj] with [hq,ix,iy,hi] using [subst_integerRect,subst_scaleMat,subst_natCode,subst_agree,subst_same]
    rw [same_coord]
    exact (scale_eq_iff hq ix iy (lt_of_lt_of_le hj hi)).iffMpr (agree_coord h hj)

theorem lex_scale_iff (hq : Γ ⊢[PRAAx] le one q) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] Fm.iff (lex reader (scaleMat (natCode q) X d one) (scaleMat (natCode q) Y d one) d)
      (lex reader X Y d) := by
  apply Prf.iffI
  · ipra_enter [h,hi,e] with [hq,ix,iy] using [subst_integerRect,subst_scaleMat,subst_natCode,subst_agree,subst_lex,subst_weak]
    have a := lex_at h hi ((agree_scale_iff hq ix iy (le_of_lt hi)).iffMpr e)
    rw [weak_coord] at a ⊢
    exact (scale_le_iff hq ix iy hi).iffMp a
  · ipra_enter [h,hi,e] with [hq,ix,iy] using [subst_integerRect,subst_scaleMat,subst_natCode,subst_agree,subst_lex,subst_weak]
    have a := lex_at h hi ((agree_scale_iff hq ix iy (le_of_lt hi)).iffMp e)
    rw [weak_coord] at a ⊢
    exact (scale_le_iff hq ix iy hi).iffMpr a

#print axioms agree_scale_iff
#print axioms lex_scale_iff

end LeanProofs.IPRA.Analysis.RationalColumnComparison
