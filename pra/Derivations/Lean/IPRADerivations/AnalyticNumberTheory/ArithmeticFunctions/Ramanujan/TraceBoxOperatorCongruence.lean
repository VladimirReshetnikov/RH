import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicOperatorMod
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxMovedCongruence

/-! # Agreement of the full translated operators

A change of representative preserves the patched operator modulo K
provided both masks agree and the stored regular actions agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameArgs diagonalArgs operatorArgs sameMask subst_sameMask operator_rect_mod
    targetField sourceField target_field source_field rankMask same_rank_mask)
open LeanProofs.IPRA.QBody (rectMod subst_rectMod localRect subst_localRect patch_rect_iff slotArgs)
open ModularArithmetic.PrimePowerCRT (part_positive subst_primePart)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameMasks (f g : PTm 2) (T P U V a K x y : PTm n) :=
  let z := translatedFrame T P U V a K x
  let w := translatedFrame T P U V a K y
  sameMask f U z w ⋏ sameMask g V z w

theorem rank_masks (f g : PTm 2) (T P U V a K x y : PTm n) :
    Γ ⊢[PRAAx] sameMasks (rankMask f targetField) (rankMask g sourceField) T P U V a K x y :=
  .andI (same_rank_mask f targetField U _ _
      (target_field P U V (diagonalArgs T a K x)) (target_field P U V (diagonalArgs T a K y)))
    (same_rank_mask g sourceField V _ _
      (source_field P U V (diagonalArgs T a K x)) (source_field P U V (diagonalArgs T a K y)))

def sameOperators (f g : PTm 2) (X Y R S : QBody) (T P U V a K x y : PTm n) :=
  rectMod (translatedOperator f g X Y) (translatedOperator f g R S) K (U*V*phi P) (U*V*phi P)
    (translatedArgs T P U V a K x) (translatedArgs T P U V a K y)

theorem translated_operator_congr (f g : PTm 2) (X Y R S : QBody) (T P U V a K x y : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] sameMasks f g T P U V a K x y)
    (e : Γ ⊢[PRAAx] sameActions X Y R S T P U V a K x y) :
    Γ ⊢[PRAAx] sameOperators f g X Y R S T P U V a K x y := by
  refine (patch_rect_iff _ _ K _ _ _ _ hk).iffMp ?_
  unfold localRect
  ipra_enter [hlt,hp] with [hP,h,e] using
    [sameMasks,sameActions,subst_sameMask,subst_localRect,subst_rectMod,subst_primePart,
      translatedFrame,operatorArgs,slotArgs,frameArgs,diagonalArgs,subst_pairT,phi]
  ipra_scope p sh Δ shifting [T,P,U,V,a,K,x,y]
  have r := moved_congr f g X Y R S T' P' U' V' a' K' x' y' p hP hlt hp h.andE₁ h.andE₂ e
  exact operator_rect_mod _ _ _ _ T' P' U' V' (translatedFrame T' P' U' V' a' K' x')
    (translatedFrame T' P' U' V' a' K' y') p p _ hP (part_positive p K' hp) r.andE₁ r.andE₂

#print axioms rank_masks
#print axioms translated_operator_congr

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
