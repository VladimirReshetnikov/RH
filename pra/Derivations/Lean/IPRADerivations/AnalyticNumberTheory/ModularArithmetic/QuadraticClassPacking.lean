import IPRADerivations.Algebra.QuadraticResiduePacking
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticLocalRectangle

/-! # A bounded word for a prime-indexed matrix

Pack the CRT of the coefficient array, using one base K² digit
per entry. Equality of words is equivalent to equality of all
the local residues. The decoded matrix is independent of the prime. -/

set_option autoImplicit false
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic.PrimePowerCRT (primePart part_dvd)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localWord (A : QBody) (K M N x : PTm n) :=
  packResidues (patch A) K M N (pairT K x)

ipra_subst localWord [subst_packResidues,subst_pairT]

theorem local_word_bound (A : QBody) (K M N x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lt (localWord A K M N x) (pw K (M*N+M*N)) :=
  (pack_residues (patch A) K M N (pairT K x) hk).andE₁

theorem local_word_at (A : QBody) (K M N x p : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] rectMod A residueMatrix (primePart p K) M N (pairT p x)
      (residueArgs K N (localWord A K M N x)) := by
  have r := pack_residues (patch A) K M N (pairT K x) hk
  have t := patch_rect A K M N x p hk hp hl
  exact rect_mod_trans A (patch A) residueMatrix _ _ _ _ _ _
    (rect_mod_symm _ _ _ _ _ _ _ t)
    (rect_mod_restrict _ _ _ _ _ _ _ _ hk (part_dvd p K) r.andE₂)

theorem local_word_iff (A B : QBody) (K M N x y : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (localWord A K M N x ≐ localWord B K M N y) (localRect A B K M N x y) := by
  have h := patch_rect_iff A B K M N x y hk
  refine .iffI ?_ (.impI (pack_residues_eq _ _ _ _ _ _ _ hk.wk (h.wk.iffMp Prf.hyp0)))
  ipra_enter [e] with [hk,h]
  have a := pack_residues (patch A) K M N (pairT K x) hk
  refine h.iffMpr (rect_mod_trans _ residueMatrix _ _ _ _ _ _ _ a.andE₂
    (rect_mod_symm _ _ _ _ _ _ _ ?_))
  unfold localWord at e
  ipra_rw [e] using [subst_rectMod,subst_residueArgs]
  exact (pack_residues (patch B) K M N (pairT K y) hk).andE₂

#print axioms subst_localWord
#print axioms local_word_bound
#print axioms local_word_at
#print axioms local_word_iff

end LeanProofs.IPRA.QBody
