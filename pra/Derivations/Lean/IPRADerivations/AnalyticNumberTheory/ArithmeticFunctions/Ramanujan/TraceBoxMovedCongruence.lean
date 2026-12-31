import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMovedMod
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationQuotient

/-! # The two local matrices of the translated operator

The masks are compared on the complete frame arguments. Agreement
on the stored actions then passes to the moved inverse on the left
and the moved frame on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame (frameArgs diagonalArgs targetField sourceField
  target_field source_field sameMask target moved movedInverse moved_rect_mod)
open LeanProofs.IPRA.QBody (rectMod local_rect_at)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moved_congr (f g : PTm 2) (X Y R S : QBody) (T P U V a K x y p : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hlt : Γ ⊢[PRAAx] lt p (succ K)) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] sameMask f U (translatedFrame T P U V a K x) (translatedFrame T P U V a K y))
    (hg : Γ ⊢[PRAAx] sameMask g V (translatedFrame T P U V a K x) (translatedFrame T P U V a K y))
    (eq : Γ ⊢[PRAAx] sameActions X Y R S T P U V a K x y) :
    let z := translatedFrame T P U V a K x
    let w := translatedFrame T P U V a K y
    Γ ⊢[PRAAx] rectMod (target (movedInverse f X targetField sourceField))
      (target (movedInverse f R targetField sourceField)) (primePart p K) (U*phi P) (U*phi P)
      (pairT p (frameArgs P U V z)) (pairT p (frameArgs P U V w)) ⋏
      rectMod (target (moved g Y sourceField targetField))
        (target (moved g S sourceField targetField)) (primePart p K) (V*phi P) (V*phi P)
        (pairT p (frameArgs P V U z)) (pairT p (frameArgs P V U w)) := by
  have u (t : PTm n) := target_field (Γ := Γ) P U V (diagonalArgs T a K t)
  have v (t : PTm n) := source_field (Γ := Γ) P U V (diagonalArgs T a K t)
  have hk := part_positive p K hp
  exact .andI
    (moved_rect_mod f targetField sourceField X R T P U V a K x y p U V _ hP hk
      (u x) (v x) (u y) (v y) hf (local_rect_at _ _ _ _ _ _ _ _ eq.andE₁ hlt hp)).andE₂
    (moved_rect_mod g sourceField targetField Y S T P U V a K x y p V U _ hP hk
      (v x) (u x) (v y) (u y) hg (local_rect_at _ _ _ _ _ _ _ _ eq.andE₂ hlt hp)).andE₁

#print axioms moved_congr

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
