import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetMod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticClassPacking

/-! # A bounded word for a cyclotomic matrix action

The first column of each regular block is the coefficient vector of
the acting element. Packing these columns therefore distinguishes the
full actions at all prime powers dividing the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic.PrimePowerCRT (part_positive)
open Totient (phi)
open LeanProofs.IPRA.QBody
  (qt_trans qt_symm congr_of_eq congr_trans congr_symm rectMod subst_rectMod rect_mod_at
    localRect subst_localRect local_rect_at localWord local_word_iff)
open CyclotomicTraceDerivative (integral_basis)
open QuadraticMonicBlocks (regular_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem target_rect_iff (A B : QBody) (P U V x y p q K : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (rectMod A B K (U*U) (phi P) (pairT p x) (pairT q y))
      (rectMod (target A) (target B) K (U*phi P) (U*phi P)
        (pairT p (frameArgs P U V x)) (pairT q (frameArgs P U V y))) := by
  refine .iffI ?_ ?_
  · ipra_enter [e] with [hp,hk]
    unfold rectMod
    ipra_enter [hr,hs] with [hp,hk,e] using [subst_rectMod,subst_pairT,frameArgs,phi]
    exact target_mod A B _ _ _ _ _ _ _ _ _ _ hk hp hr hs e
  ipra_enter [e] with [hp,hk]
  unfold rectMod
  ipra_enter [hs,hh] with [hp,hk,e] using [subst_rectMod,subst_pairT,frameArgs,phi]
  ipra_scope [s,h] sh Δ shifting [P,U,V,x,y,p,q]
  have d := ZB.rowMajor_index U' U' s hs
  have r := Order.mul_add_lt_mul d.andE₁ hh
  have c := Order.mul_add_lt_mul d.andE₂.andE₁ (le_trans (Common.one_le_succ h) hh)
  have read (X : QBody) (z t : PTm _) :=
    qt_trans (X.cell_congr (pairT t z) d.andE₂.andE₂ (.eqRefl h))
      (qt_symm (qt_trans (target_read X P' U' V' z t _ _)
        (regular_first X _ _ U' (pairT t z) (quo s U') (rem s U') h (integral_basis P' hp) hh)))
  exact congr_trans (congr_of_eq hk (read A x' p'))
    (congr_trans (rect_mod_at _ _ _ _ _ _ _ _ _ e r c)
      (congr_symm (congr_of_eq hk (read B y' q'))))

theorem local_target_iff (A B : QBody) (P U V x y K : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] Fm.iff (localRect A B K (U*U) (phi P) x y)
      (localRect (target A) (target B) K (U*phi P) (U*phi P)
        (frameArgs P U V x) (frameArgs P U V y)) := by
  refine .iffI ?_ ?_ <;> ipra_enter [e] with [hp] <;> unfold localRect
  · ipra_enter [hl,hr] with [hp,e] using [subst_localRect,frameArgs,subst_pairT,phi]
    exact (target_rect_iff A B _ _ _ _ _ _ _ _ hp (part_positive _ _ hr)).iffMp
      (local_rect_at _ _ _ _ _ _ _ _ e hl hr)
  ipra_enter [hl,hr] with [hp,e] using [subst_localRect,frameArgs,subst_pairT,phi]
  exact (target_rect_iff A B _ _ _ _ _ _ _ _ hp (part_positive _ _ hr)).iffMpr
    (local_rect_at _ _ _ _ _ _ _ _ e hl hr)

theorem local_word_iff_target (A B : QBody) (P U V x y K : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (localWord A K (U*U) (phi P) x ≐ localWord B K (U*U) (phi P) y)
      (localRect (target A) (target B) K (U*phi P) (U*phi P)
        (frameArgs P U V x) (frameArgs P U V y)) :=
  (local_word_iff A B K (U*U) (phi P) x y hk).iffTrans (local_target_iff A B P U V x y K hp)

#print axioms target_rect_iff
#print axioms local_target_iff
#print axioms local_word_iff_target

end LeanProofs.IPRA.Analysis.CyclotomicFrame
