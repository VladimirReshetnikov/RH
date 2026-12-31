import IPRADerivations.Algebra.QuadraticRectangleMod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticMatrixPatch

/-! # Chinese remaindering for rectangular arrays of quadratic residues

A pair of local matrices agrees at each prime power exactly when the
two patched matrices agree modulo the full positive modulus. The
dimensions and the parameters of both families are arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ)
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic.PrimePowerCRT (primePart subst_primePart part_dvd)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localRect (A B : QBody) (K M N x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    rectMod A B (primePart (var 0) (Syn.shift K)) (Syn.shift M) (Syn.shift N)
      (pairT (var 0) (Syn.shift x)) (pairT (var 0) (Syn.shift y)))

ipra_subst localRect [Fermat.subst_prime,subst_primePart,subst_rectMod,subst_pairT]

theorem local_rect_at (A B : QBody) (K M N x y p : PTm n)
    (h : Γ ⊢[PRAAx] localRect A B K M N x y)
    (hlt : Γ ⊢[PRAAx] lt p (succ K)) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rectMod A B (primePart p K) M N (pairT p x) (pairT p y) := by
  ipra_elim h at p with [hlt,hp] using
    [localRect,Fermat.subst_prime,subst_primePart,subst_rectMod,subst_pairT]

theorem patch_rect (A : QBody) (K M N x p : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] rectMod (patch A) A (primePart p K) M N (pairT K x) (pairT p x) := by
  unfold rectMod
  ipra_enter [_hi,_hj] with [hk,hp,hlt] using [subst_primePart,subst_pairT,Fermat.subst_prime]
  exact patch_cell A _ _ _ _ _ hk hp hlt

theorem patch_rect_iff (A B : QBody) (K M N x y : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (localRect A B K M N x y)
      (rectMod (patch A) (patch B) K M N (pairT K x) (pairT K y)) := by
  refine .iffI ?_ ?_
  · ipra_enter [h] with [hk]
    unfold rectMod
    ipra_enter [hi,hj] with [hk,h] using [subst_localRect,subst_pairT]
    refine congr_patch B _ _ _ _ _ hk ?_
    ipra_enter [hlt,hp] with [hk,h,hi,hj] using
      [subst_localRect,liftQ,liftZ,cell,val,ZB.subst_val,subst_pairT]
    have t := local_rect_at A B _ _ _ _ _ _ h hlt hp
    exact congr_trans (patch_cell A _ _ _ _ _ hk hp hlt) (rect_mod_at A B _ _ _ _ _ _ _ t hi hj)
  · ipra_enter [h] with [hk]
    unfold localRect
    ipra_enter [hlt,hp] with [hk,h] using [subst_rectMod,subst_pairT]
    ipra_scope p sh Δ
    have a := patch_rect A (sh K) (sh M) (sh N) (sh x) p hk hp hlt
    have b := patch_rect B (sh K) (sh M) (sh N) (sh y) p hk hp hlt
    have r := rect_mod_restrict _ _ _ _ _ _ _ _ hk (part_dvd p (sh K)) h
    exact rect_mod_trans _ _ _ _ _ _ _ _ _ (rect_mod_symm _ _ _ _ _ _ _ a)
      (rect_mod_trans _ _ _ _ _ _ _ _ _ r b)

#print axioms subst_localRect
#print axioms local_rect_at
#print axioms patch_rect
#print axioms patch_rect_iff

end LeanProofs.IPRA.QBody
