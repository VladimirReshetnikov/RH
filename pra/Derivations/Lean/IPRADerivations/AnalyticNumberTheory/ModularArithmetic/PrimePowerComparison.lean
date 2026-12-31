import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerMatrix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerDetection
import IPRADerivations.DiophantineNumberTheory.SignedRemainderRestriction

/-! # Comparing global signed data with a family of local representatives

It suffices to compare each entry modulo the p-part of K for primes
p ≤ K. The assembled array then agrees with the global one modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_range rem_remainder_of_dvd)
open LeanProofs.IPRA.ZB (sameMod matrixMod sameMod_at matrixMod_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localVector (f g : ZB) (N x y K : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    sameMod f g (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift y)) (primePart (var 0) (Syn.shift K)))

def localMatrix (R U : ZB) (L N x y K : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    matrixMod R U (Syn.shift L) (Syn.shift N) (Syn.shift x) (pairT (var 0) (Syn.shift y))
      (primePart (var 0) (Syn.shift K)))

ipra_subst localVector [Fermat.subst_prime,ZB.subst_sameMod,subst_pairT,subst_primePart]
ipra_subst localMatrix [Fermat.subst_prime,ZB.subst_matrixMod,subst_pairT,subst_primePart]

theorem detect_signed (a b : ZT n) (K : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
      remainder (a.subst (fun i => var i.succ)) (primePart (var 0) (Syn.shift K)) ≐
      remainder (b.subst (fun i => var i.succ)) (primePart (var 0) (Syn.shift K)))) :
    Γ ⊢[PRAAx] remainder a K ≐ remainder b K := by
  have e := fun z => (Division.div_mod_of_lt (Common.pos_of_one_le hk) (remainder_range z K hk)).andE₂
  refine (e a).eqSymm.eqTrans ((detect K _ _ hk ?_).eqTrans (e b))
  ipra_enter [hlt,hp] with [hk] using [subst_remainder]
  exact (rem_remainder_of_dvd _ hk (part_positive _ _ hp) (part_dvd _ _)).eqTrans
    (((h.allOpen.wk.wk.impE hlt).impE hp).eqTrans
      (rem_remainder_of_dvd _ hk (part_positive _ _ hp) (part_dvd _ _)).eqSymm)

theorem compare_vector (f g : ZB) (N x y K : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] localVector f g N x y K) :
    Γ ⊢[PRAAx] sameMod f (patched g) N x (pairT K y) K := by
  unfold sameMod
  ipra_enter [hj] with [hk,h] using [subst_localVector,subst_pairT]
  refine detect_signed _ _ _ hk ?_
  ipra_enter [hlt,hp] with [hk,hj,h] using
    [subst_remainder,ZB.subst_val,subst_pairT,subst_localVector]
  ipra_specialize h at (var 0) as a with [hlt,hp] using
    [localVector,Fermat.subst_prime,ZB.subst_sameMod,subst_pairT,subst_primePart]
  exact (sameMod_at a hj).eqTrans (patched_at g _ _ _ _ hk hp hlt).eqSymm

theorem compare_matrix (R U : ZB) (L N x y K : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] localMatrix R U L N x y K) :
    Γ ⊢[PRAAx] matrixMod R (patchMatrix U) L N x (pairT K y) K := by
  unfold matrixMod sameMod
  ipra_enter [hi,hj] with [hk,h] using [subst_localMatrix,subst_pairT]
  refine detect_signed _ _ _ hk ?_
  ipra_enter [hlt,hp] with [hk,hi,hj,h] using
    [subst_remainder,ZB.subst_val,subst_pairT,subst_localMatrix]
  ipra_specialize h at (var 0) as a with [hlt,hp] using
    [localMatrix,Fermat.subst_prime,ZB.subst_matrixMod,subst_pairT,subst_primePart]
  exact (sameMod_at (matrixMod_at a hi) hj).eqTrans (matrix_at U _ _ _ _ _ hk hp hlt).eqSymm

#print axioms subst_localVector
#print axioms subst_localMatrix
#print axioms detect_signed
#print axioms compare_vector
#print axioms compare_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
